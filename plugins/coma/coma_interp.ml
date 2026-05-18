open Why3
open Term
open Ty
open Coma_logic

type config = {
  conf_pm_std : Pmodule.pmodule;
  conf_pm_lst : Pmodule.pmodule;
  conf_kn_std : Decl.known_map;
  conf_kn_lst : Decl.known_map;
  conf_kn_mod : Decl.known_map;
  conf_th_mod : Theory.theory;
  conf_why3_c : Whyconf.config;
  conf_why3_e : Env.env;
  conf_rac_pv : (string * Driver.driver * Call_provers.resource_limits) option;
}


(** {2 Error reporting} *)

type eval_error =
  | Internal of string * string
  | BadArity of int * int
  | UnboundRef of vsymbol
  | UnboundTerm of vsymbol
  | UnboundHandler of hsymbol
  | BadApplication of string * string

exception Eval_error of string option * eval_error

let param_kind = function
  | Pt _ -> "type"
  | Pv _ -> "data"
  | Pr _ -> "reference"
  | Pc _ -> "continuation"

let arg_kind = function
  | At _ -> "type"
  | Av _ -> "data"
  | Ar _ -> "reference"
  | Ac _ -> "continuation"

let string_of_error hname error =
  let prefix = match hname with
    | Some hname ->
        Format.sprintf "In handler \"%s\": " hname
    | None ->
        ""
  in
  match error with
  | BadArity (expected, given) ->
      Format.sprintf "%s Handler with arity %d called with %d arguments." prefix expected given
  | Internal (fname, msg) ->
      Format.sprintf "Internal error (in \"%s\"): %s" fname msg
  | UnboundRef vsym ->
      Format.asprintf "%s Unbound ref %a." prefix Pretty.print_vs vsym
  | UnboundTerm vsym ->
      Format.asprintf "%s Unbound term %a." prefix Pretty.print_vs vsym
  | UnboundHandler hsym ->
      Format.asprintf "%s Unbound handler %a." prefix Coma_syntax.PP.pp_hs hsym
  | BadApplication (param, arg) ->
      Format.sprintf "%s Bad application expected %s param, got %s argument"
        prefix param arg

let raise_bad_arity ?hname expected given =
  raise (Eval_error (hname, BadArity (expected, given)))

let raise_internal_error fname msg =
  raise (Eval_error (None, Internal (fname, msg)))

let raise_unbound_ref ?hname vsym =
  raise (Eval_error (hname, UnboundRef vsym))

let raise_unbound_handler ?hname hsym =
  raise (Eval_error (hname, UnboundHandler hsym))

let raise_bad_application ?hname param arg =
  raise (Eval_error (hname, BadApplication (param_kind param, arg_kind arg)))

let expected_data ?hname arg =
  raise (Eval_error (hname, BadApplication ("data", arg_kind arg)))

let expected_cont ?hname arg =
  raise (Eval_error (hname, BadApplication ("continuation", arg_kind arg)))

let expected_ty ?hname arg =
  raise (Eval_error (hname, BadApplication ("type", arg_kind arg)))

let debug_coma_env =
  Debug.register_flag
          "coma_ienv"
          ~desc:"Coma@ debug@ logs@ also@ prints@ interpreter@ environment@ informations."
let debug_coma_handlers =
  Debug.register_flag
          "coma_ihandlers"
          ~desc:"Coma@ debug@ logs@ also@ prints@ known@ handlers@."
let debug_coma_closures =
  Debug.register_flag
          "coma_iclosures"
          ~desc:"Display@ closure@ env@ during@ application@."
let debug_coma_state =
  Debug.register_flag
          "coma_istate"
          ~desc:"Print@ Coma@ interpreter@ state."
let debug_coma_task =
  Debug.register_flag
          "coma_itask"
          ~desc:"Print@ Coma@ interpreter@ task."
let debug_coma_prover =
  Debug.register_flag
          "coma_iprover"
          ~desc:"Print@ Coma@ interpreter@ prover."
let debug_coma_prim =
  Debug.register_flag
          "coma_iprim"
          ~desc:"Print@ Coma@ interpreter@ primitives@ in@ a@ special@ format."
let debug_coma_raw =
  Debug.register_flag
          "coma_iraw"
          ~desc:"Print@ Coma@ raw@ AST@ instead@ of@ pretty@ printing."
let debug_coma_normalize =
  Debug.register_flag
          "coma_inormalize"
          ~desc:"Print@ informations@ when@ Coma@ interpreter@ performs@ term@ normalization."
let debug_coma_verbose =
  Debug.register_flag
          "coma_iverbose"
          ~desc:"Enables@ every@ Coma@ interpreter@ debug@ flag."
let debug_coma_verbose2 =
  Debug.register_flag
          "coma_iverbose2"
          ~desc:"Enables@ every@ Coma@ interpreter@ debug@ flag@ (except@ coma_iraw)."


let init_debug_flags () =
  if Debug.test_flag debug_coma_verbose || Debug.test_flag debug_coma_verbose2 then
    begin
      Debug.set_flag debug_coma_env;
      Debug.set_flag debug_coma_handlers;
      Debug.set_flag debug_coma_state;
      Debug.set_flag debug_coma_prim;
      Debug.set_flag debug_coma_normalize;
      Debug.set_flag debug_coma_closures
    end;
  if Debug.test_flag debug_coma_verbose then
    begin
      Debug.set_flag debug_coma_raw;
    end


(** {2 Execution log} *)

type log_event =
  | Log_terminate of string
  | Log_assertion_undecided of Term.term
  | Log_output of Term.term
  | Log_info of string

let pp_log_event fmt ev =
  match ev with
  | Log_terminate s ->
      Format.fprintf fmt "@[execution terminated:@ %s@]" s
  | Log_assertion_undecided t ->
      Format.fprintf fmt "@[<hov 2>Assertion undecided:@ file %a,@ @ @[{ %a }@]@]"
        Loc.pp_position (List.hd t.t_locs) Pretty.print_term t
  | Log_output t ->
      Format.fprintf fmt "@[<hov 2>Printing term:@ @[{ %a }@]@]" Pretty.print_term t
  | Log_info s ->
      Format.fprintf fmt "@[miscellanous:@ %s@]" s

let execution_log : log_event list ref = ref []

exception Execution_terminated

let record_event ev =
  execution_log := ev :: !execution_log

let execution_terminated fmt =
  Format.kasprintf
    (fun s ->
       execution_log := List.rev (Log_terminate s :: !execution_log);
       raise Execution_terminated)
    fmt

let get_log () = !execution_log

(** {2 Execution environment} *)

module Env = struct
  type value =
    | Vlam of env ref * (param * argument) list * param list * expr
    | Vfun of bool * (env -> argument list -> value)

  and task =
    { task_obj : Why3.Task.task;              (* The actual task to be sent to the prover *)
      task_env : term Mvs.t;                  (* The task's term environment *)
      task_map : lsymbol Mvs.t;               (* Bindings from program symbols to task symbols *)
      task_ref : (lsymbol * term) ref Mvs.t } (* The task's ref environment *)

  and env =
    { env_func : value Mhs.t;               (* closures and primitives          *)
      env_type : ty Mtv.t;                  (* type substitutions               *)
      env_term : term Mvs.t;                (* terms                            *)
      env_tref : term ref Mvs.t;            (* references                       *)
      env_reng : Reduction_engine.engine;   (* reduction engine                 *)
      env_conf : config;                    (* configuration informations       *)
      env_task : task  }                    (* a task to be sent to the prover  *)

  type t = env

  let reduction_engine_params =
    Reduction_engine.{
      compute_defs = true;
      compute_builtin = true;
      compute_def_set = Sls.empty;
      compute_max_quantifier_domain = 10
    }

  let make_engine config =
    let decl =
      Decl.(
        merge_known config.conf_kn_std @@
        merge_known config.conf_kn_lst config.conf_kn_mod)
    in
    Reduction_engine.create reduction_engine_params config.conf_why3_e decl

  let make_henv env defns prims =
    Mhs.fold (fun hs (_, _, pl, b) e ->
      if Mhs.mem hs e then
        e
      else
        Mhs.add hs (Vlam (env, [], pl, b)) e)
    defns prims

  let empty_task { conf_th_mod; _ } = {
    task_obj = Task.use_export None conf_th_mod;
    task_env = Mvs.empty;
    task_map = Mvs.empty;
    task_ref = Mvs.empty
  }

  let empty_env config = {
    env_func = Mhs.empty;
    env_type = Mtv.empty;
    env_term = Mvs.empty;
    env_tref = Mvs.empty;
    env_reng = make_engine config;
    env_conf = config;
    env_task = empty_task config;
  }

  let make prims config defns =
    init_debug_flags ();
    let dummy = ref (empty_env config) in
    let res = {
      env_func = make_henv dummy defns prims;
      env_type = Mtv.empty;
      env_term = Mvs.empty;
      env_tref = Mvs.empty;
      env_reng = make_engine config;
      env_conf = config;
      env_task = empty_task config;
      } in
    dummy := res;
    res


(** {2 Pretty-printing} *)

  let pp_coma fmt expr =
    if Debug.test_flag debug_coma_raw then
      Coma_syntax.PPraw.pp_expr fmt expr
    else
      Coma_syntax.PP.pp_expr fmt expr

  let pp_binding ppl ppr fmt (lhs, rhs) =
    Format.fprintf fmt "@[%a ->@ %a@]"
      ppl lhs
      ppr rhs

  let pp_bindings ppl ppr fmt bindings =
    Format.fprintf fmt "@[%a@]"
      (Pp.print_list Pp.semi (pp_binding ppl ppr))
      bindings

  let pp_type_bindings =
    pp_bindings Pretty.print_tv Pretty.print_ty

  let pp_term_bindings =
    pp_bindings Pretty.print_vs Pretty.print_term

  let pp_param_bindings =
    pp_bindings Coma_syntax.PP.pp_param Coma_syntax.PP.pp_arg

  let pp_ref_bindings =
    pp_bindings Pretty.print_vs
      (fun fmt r -> Pretty.print_term fmt !r)


  let pp_vclosure fmt id args params body =
    Format.fprintf fmt "@[<hv 4> (let %a @[%a@] @[%a@] = %a@]@."
    Coma_syntax.PP.pp_hs id
    pp_param_bindings args
    (Pp.print_list Pp.space Coma_syntax.PP.pp_param) params
    pp_coma body

  let pp_closure fmt = function
    | (id, Vlam (_, args, params, body)) -> (* TODO: print env *)
        pp_vclosure fmt id args params body
    | (id, Vfun _) ->
        Format.fprintf fmt "@[<hv 4> (let %a = <primitive>)@]@."
          Coma_syntax.PP.pp_hs id

  let print_types fmt { env_type; _ } =
    Format.fprintf fmt "@[(types): {@ @[<hv 4>%a@]@]@.}@."
      pp_type_bindings (Mtv.bindings env_type)

  let print_terms fmt { env_term; _ } =
    Format.fprintf fmt "@[(terms): {@ @[<hv 4>%a@]@]@.}@."
      pp_term_bindings (Mvs.bindings env_term)

  let print_task_env fmt { env_task = { task_env; _ }; _ } =
    Format.fprintf fmt "@[(task env): {@ @[<hv 4>%a@]@]@.}@."
      pp_term_bindings (Mvs.bindings task_env)

  let print_task_ctx fmt { env_task = { task_obj; _ }; _ } =
    Format.fprintf fmt "@[(task context): {@ @[<hv 4>%a@]@]@.}@."
      (Pp.print_list Pp.comma Pretty.print_decl)
      (Task.task_decls task_obj)

  let print_handlers fmt { env_func; _ } =
    Format.fprintf fmt "@[<hv 2>(handlers): {@ @[<hv 4>%a@]@]@.}@."
      (Pp.print_list Pp.space pp_closure)
      (Mhs.bindings env_func)

  let print_refs fmt { env_tref; _ } =
    Format.fprintf fmt "@[<hv2>(references): {@ @[<hv 4>%a@]@]@.}@."
      pp_ref_bindings (Mvs.bindings env_tref)

  let dprint_env fmt env =
      if Debug.test_flag debug_coma_env then
        (print_types fmt env;
         print_terms fmt env;
         print_refs fmt env;
         print_task_env fmt env);
      if Debug.test_flag debug_coma_task then
        Format.fprintf fmt "@[%a@]" print_task_ctx env;
      if Debug.test_flag debug_coma_handlers then
        print_handlers fmt env
      else
        Format.fprintf fmt ""

  let print_env fmt env =
    Format.fprintf fmt "@[";
    print_types fmt env;
    print_terms fmt env;
    print_refs fmt env;
    print_task_env fmt env;
    print_task_ctx fmt env;

    if Debug.test_flag debug_coma_handlers then
      print_handlers fmt env;

    Format.fprintf fmt "@]"

  let print_task fmt (env, task) =
      Format.fprintf fmt "@[Task Environment:@ @[{%a}@]@."
        dprint_env env;
      Format.fprintf fmt "@[Task context:@ @[%a@]@."
        Pretty.print_sequent task

  let print_state expr env =
    if Debug.test_flag debug_coma_state then
      begin
        Debug.dprintf debug_coma_state "@[evaluating expression:@ %a@ %s@ %a@]@."
          pp_coma expr
          (if Debug.test_flag debug_coma_env then "in environment: " else "")
          dprint_env env
      end

  let get_subst { env_type; env_term; env_tref } =
    env_type,
    Mvs.union
      (fun _ _ _ -> raise_internal_error "get_subst" "Symbol appears both in l_env and r_env")
      env_term
      (Mvs.map (!) env_tref)


  let get_task { env_task = { task_obj; _}; _ } = task_obj

  let get_env_config { env_conf; _ } = env_conf

  let call_reduction_engine term env =
    Reduction_engine.normalize ~step_limit:1000 ~limit:1000 env.env_reng (get_subst env) term

  let basic_subst term env =
    (* FIXME(Mael & Claude) why isn't reduction_engine capable of doing this by itself ?
       See test "rev_append.Coma.test" for an example (l -> r4; r4 -> <some list>, but l is always
       normalized to r4) *)
    match term.t_node with
    | Tvar vsym ->
        let res = Mvs.find_opt vsym env.env_term in
        if Option.is_some res then res
        else Option.map (!) @@ Mvs.find_opt vsym env.env_tref
    | _ ->
        None

  let normalize_term term env =
    Debug.dprintf debug_coma_normalize "@[About to normalize term @[%a@]@ in type env @[%a@]@ and env @[%a@]@ and ref env @[%a@]@."
      Pretty.print_term term print_types env print_terms env print_refs env;
    let term' = call_reduction_engine term env in
    let res = match basic_subst term' env with
    | Some t -> call_reduction_engine t env
    | None   -> term' in

    Debug.dprintf debug_coma_normalize "@[Normalized term is @[%a@]@]@."
      Pretty.print_term res;
    res

  let normalize_args args env =
    let extend env = function
      | Pt tvsym, At ty ->
          { env with env_type = Mtv.add tvsym ty env.env_type }
      | _ -> env
    in
    let env = List.fold_left extend env args in
    let norm_arg = function
      | (Pt _, At _) as pa ->
          pa
      | Pv vsym, Av term ->
          let term' = normalize_term term env in
          (Pv vsym, Av term')
      | Pr psym, Ar asym ->
          (Pr psym, Ar asym)
      | (Pc _, Ac _) as pa ->
          pa
      | p, a ->
          raise_bad_application p a
    in
    List.map norm_arg args

  let fresh_lsym env vsym =
    let id = Ident.id_clone vsym.vs_name in
    let vs_ty = Ty.ty_inst (fst (get_subst env)) vsym.vs_ty in
    Term.create_fsymbol id [] vs_ty

  let add_log ?(normalize=true) vsym term env =
    Debug.dprintf debug_coma_state "@[add_log(normalize=%s, %a)@]@."
      (string_of_bool normalize) Pretty.print_term term;
    let term' = if normalize
                then normalize_term term env
                else term
    in

    let lsym = fresh_lsym env vsym in

    let task_map = Mvs.add vsym lsym env.env_task.task_map in
    let task_env = Mvs.add vsym term env.env_task.task_env in
    let task_obj = Task.add_logic_decl (get_task env) [Decl.make_ls_defn lsym [] term'] in

    let env_task = { env.env_task with task_env; task_map; task_obj } in
    let env_term = Mvs.add vsym term' env.env_term in

    { env with env_term; env_task }

  let add_ref vsym rterm env =
    let lsym = fresh_lsym env vsym in

    let task_map = Mvs.add vsym lsym env.env_task.task_map in
    let task_ref = Mvs.add vsym (ref (lsym, !rterm)) env.env_task.task_ref in
    let task_obj = Task.add_logic_decl (get_task env) [Decl.make_ls_defn lsym [] !rterm] in

    let env_task = { env.env_task with task_map; task_obj; task_ref } in
    let env_tref = Mvs.add vsym rterm env.env_tref in

    { env with env_task; env_tref }

  let add_lam local_env hsym args params body env =
    { env with
      env_func = Mhs.add hsym (Vlam (local_env, args, params, body)) env.env_func }

  let update_ref vsym term env =
    begin
      match Mvs.find_opt vsym env.env_tref with
      | Some r ->
          r := term
      | None ->
          raise_unbound_ref ~hname:"update_ref" vsym
    end;

    match Mvs.find_opt vsym env.env_task.task_ref with
    | Some r ->
        r := (fresh_lsym env vsym, term)
    | None ->
        raise_internal_error "update_ref"
        (Format.asprintf "symbol \"%a\" found in env_tref but not in task_ref" Pretty.print_vs vsym)

  let extend_with_args caller_env args env =
    let extend_vals env = function
      | Pt tvsym, At ty ->
          { env with env_type = Mtv.add tvsym ty env.env_type }
      | Pv vsym, Av term ->
          add_log ~normalize:false vsym term env
      | Pr psym, Ar asym ->
          begin match Mvs.find_opt asym caller_env.env_tref with
          | Some rt ->
              add_ref psym rt env
          | None ->
              raise_unbound_ref asym
          end
      | (Pc _, Ac _) ->
          raise_internal_error "extend_with_args" "continuation argument after partition"
      | p, a ->
          raise_bad_application p a
    in
    let extend_conts cenv env = function
      | Pc (hsym, _, params), Ac expr ->
          { env with
            env_func = Mhs.add hsym (Vlam (cenv, [], params, expr)) env.env_func }
      | _, _ ->
          raise_internal_error "extend_with_args" "value argument after partition"
    in
    let cargs, vargs = List.partition (function Pc _, Ac _ -> true | _ -> false) args in
    let extended_env = List.fold_left extend_vals env vargs in
    let extended_caller_env = List.fold_left extend_vals caller_env vargs in
    List.fold_left (extend_conts (ref extended_caller_env)) extended_env cargs


  (* Returns two task (one with 'goal', one with its negation), and the environment
     where 'goal' is axiomatized. *)
  let build_task env goal =
    let { task_env; task_obj; task_ref; task_map } = env.env_task in

    (* Check if any reference needs to be updated in the task *)
    let task_obj', task_map =
      Mvs.mapi_fold (fun vsym lsym task ->
        match Mvs.find_opt vsym task_ref with
        | Some { contents = (lsym', term) } ->
            if lsym = lsym' then
              (* Ref has not been modified, nothing to do *)
              task, lsym
            else
              (* Ref has been modified, update task_map and extend task_obj *)
              let task' = Task.add_logic_decl task [Decl.make_ls_defn lsym' [] term] in
              task', lsym'
        | None ->
            (* Not a reference *)
            task, lsym)
      task_map task_obj
    in

    let task_res = (* The task to be sent *)
      let goal_id = Decl.create_prsymbol (Ident.id_fresh "goal") in
      Task.add_prop_decl task_obj' Decl.Pgoal goal_id goal
    in
    let task_neg = (* The task to be sent in case of failure *)
      let goal_id = Decl.create_prsymbol (Ident.id_fresh "goal_neg") in
      Task.add_prop_decl task_obj' Decl.Pgoal goal_id (Term.t_not goal)
    in
    let task_obj = (* The task to be used after assertion *)
      let goal_id = Decl.create_prsymbol (Ident.id_fresh "Assumption") in
      Task.add_prop_decl task_obj' Decl.Paxiom goal_id goal
    in

    let env_task = { task_env; task_obj; task_map; task_ref; } in
    let env_res = { env with env_task } in

    task_res, task_neg, env_res

  let hfind hsym env =
    match Mhs.find_opt hsym env.env_func with
    | Some (Vlam (lenv, args, params, body)) ->
        Vlam (lenv, args, params, body)
    | Some (Vfun (ha, fn)) ->
        Vfun (ha, fn)
    | None ->
        raise_unbound_handler hsym

  let find_hname name { env_func; _ } =
    Mhs.fold_left (fun acc hsym lam ->
      if hsym.hs_name.Ident.id_string = name then
        Some lam
      else
        acc)
    None env_func

  let get_rac_prover { env_conf }  =
    env_conf.conf_rac_pv

end

module Primitives =
  struct
    open Env

    let std_prims eval_cont =
      let _halt _env = function
        | [] ->
            execution_terminated "halt"
        | l ->
            raise_bad_arity ~hname:"Std.halt" 0 (List.length l)
      in
      let _fail _env = function
        | [] ->
            execution_terminated "fail"
        | l ->
            raise_bad_arity ~hname:"Std.fail" 0 (List.length l)
      in
      let rec _if env = function
        | [(Av term); (Ac _then); (Ac _else)] ->
            let t = Env.normalize_term term env in
            if t_equal t t_bool_true then
              eval_cont _then env
            else if t_equal t t_bool_false then
              eval_cont _else env
            else
              execution_terminated "@[<hov 2>File %a,@ if condition undecided:@ @[{ %a }@]@]@."
                Loc.pp_position (List.hd term.t_locs) Pretty.print_term term
        | [(Av _); (Ac _); t] | [(Av _); t; _] ->
            expected_cont t
        | [t; _; _] ->
            expected_data t
        | l when List.length l < 3 ->
            Vfun (true, (fun env args -> _if env (l @ args)))
        | l ->
            raise_bad_arity ~hname:"Std.if" 3 (List.length l)
      in
      let _exit env = function
        | [Av term] ->
            Debug.dprintf debug_coma_state "@[stdlib.exit %a@]@." Pretty.print_term term;
            let t = Env.normalize_term term env in
            execution_terminated "@[exit @[%a@]@]" Pretty.print_term t
        | [c] ->
            expected_data c
        | l ->
            raise_bad_arity ~hname:"Std.exit" 1 (List.length l)
      in
      let rec _print_any env = function
        | [At _; Av term; Ac cont] ->
            let t = Env.normalize_term term env in
            Debug.dprintf debug_coma_prim "@[(print_any)@ %a@ in env @[{ %a }@]@]@."
              Pretty.print_term t Env.dprint_env env;
            record_event (Log_output t);
            Format.printf "%a" Pretty.print_term t;
            eval_cont cont env
        | [ At _; Av _; c] ->
            expected_cont c
        | [At _; c; _] ->
            expected_data c
        | [c; _; _ ] ->
            expected_ty c
        | l when List.length l < 3 ->
            Vfun (true, (fun env args -> _print_any env (l@args)))
        | l ->
            raise_bad_arity ~hname:"Std.print_any" 3 (List.length l)
      in
      let _print_newline env = function
        | [Ac cont] ->
            Debug.dprintf debug_coma_prim "@[(print_newline)@ in env @[{ %a }@]@]@." Env.dprint_env env;
            Format.printf "@.";
            eval_cont cont env
        | [c] ->
            expected_cont c
        | l ->
            raise_bad_arity ~hname:"Std.print_newline" 1 (List.length l)
      in
      [
        ( "halt",          _halt,          false );
        ( "fail",          _fail,          false  );
        ( "if"  ,          _if,            true  );
        ( "exit",          _exit,          true  );
        ( "print",         _print_any,     true  );
        ( "print_newline", _print_newline, true  );
      ]

    let list_prims eval_cont =
      let rec _unList env  = function
        | [At _; Av lst; Ac onCons; Ac onNil] ->
            (* Beware: the following magic trick only words because
               we know how lists are defined. It won't work for
               arbitrary ADTs. *)
            begin
              let term = Env.normalize_term lst env in
              match term.t_node with
              | Tapp (_, [h; t]) -> (* Cons h t *)
                  begin match eval_cont onCons env with
                  | Vlam (local_env, [], [Pv vh; Pv vt], body) ->
                      let h = Env.normalize_term h env
                      and t = Env.normalize_term t env in

                      let new_env = Env.add_log vh h !local_env
                        |> Env.add_log vt t
                      in
                      begin match eval_cont body new_env with
                      | Vlam (local_env, [], [Pv ph; Pv pt], body) ->
                          let env' = Env.extend_with_args new_env [(Pv ph, Av h); (Pv pt, Av t)] !local_env in
                          eval_cont body env'
                      | Vlam _ ->
                          raise_internal_error "unList" "sub-lambda with wrong arity"
                      | e ->
                          e
                      end

                  | _ ->
                      raise_internal_error "List.unList(Cons h t)" "Wrong shape"
                end
              | Tapp (_, []) ->     (* Nil *)
                  eval_cont onNil env
              | _ ->
                  execution_terminated "@[List.unList: Cannot destruct term@ @[%a@]@]"
                    Pretty.print_term term
            end
        | l when List.length l < 4 ->
            Vfun (true, (fun env cont -> _unList env (l@cont)))
        | l ->
            raise_bad_arity ~hname:"List.unList" 4 (List.length l)
      in
      [
        ("unList", _unList, true);
      ]

    let make_std config eval_cont =
      List.fold_left
        (fun acc (name, prim, has_args) ->
          let hs = Coma_typing.find_hs config.conf_pm_std [name] in
          Mhs.add hs (Vfun (has_args, prim)) acc)
        Mhs.empty
        (std_prims eval_cont)

    let make_list config eval_cont =
      List.fold_left
        (fun acc (name, prim, has_args) ->
          let hs = Coma_typing.find_hs config.conf_pm_lst [name] in
          Mhs.add hs (Vfun (has_args, prim)) acc)
        Mhs.empty
        (list_prims eval_cont)
  end


let combine_partial_lists l1 l2 =
  let rec aux l1 l2 acc =
    match l1, l2 with
    | h1::t1, h2::t2 ->
        aux t1 t2 ((h1, h2) :: acc)

    | l1, [] ->
        List.rev acc, l1

    | [], _ ->
        raise (Invalid_argument "combine_partial_lists")
  in
  aux l1 l2 []


let call_prover (command,driver,limits) task env =
  let config = Env.get_env_config env in
  let why3_config = config.conf_why3_c in
  let main = Whyconf.get_main why3_config in
  let result : Call_provers.prover_result =
    Call_provers.wait_on_call
      (Driver.prove_task
         ~limits
         ~config:main
         ~command
         driver
         task)
  in
  result.Call_provers.pr_answer

let run_assertion prover task task_neg env =
  Debug.dprintf debug_coma_prover "@[Running assertion:@ @[%a]@]@."
    Env.print_task (env, task);
  match call_prover prover task env with
  | Call_provers.Valid -> Some true
  | _ -> begin
    Debug.dprintf debug_coma_prover "@[Prover result not valid. Retry with negation@ @[%a@]@]@."
      Env.print_task (env, task_neg);
    match call_prover prover task_neg env with
    | Call_provers.Valid -> Some false
    | _                  -> None
  end


(** {2 Interpretation engine} *)

type env = Env.t

and value = Env.value =
  | Vlam of env ref * (param * argument) list * param list * expr
  | Vfun of bool * (env -> argument list -> value)

let rec eval_expr expr env =
  Env.print_state expr env;
  match expr with
  | Esym (hsym, _) ->
      (* FIXME: one should eval the obtained handler if it has no argument ? *)
      Env.hfind hsym env

  | Eapp _ ->
      let expr, args = uncurry_app expr [] in
      eval_app expr args env

  | Elam (params, exp) ->
      Vlam (ref env, [], params, exp)

  | Edef (cont, not_rec, defs) ->
      let renv = ref env in
      let new_env =
        List.fold_left
          (fun e (hsym, _, params, body) ->
            if not_rec then
              ref (Env.add_lam e hsym [] params body !e)
            else (
              renv := (Env.add_lam renv hsym [] params body !renv);
              renv))
          renv defs
      in
      eval_cont cont !new_env

  | Eset (cont, assigns) ->
      List.iter (fun (vsym, term) ->
        let term' = Env.normalize_term term env in
        Env.update_ref vsym term' env)
      assigns;
      eval_cont cont env

  | Elet (cont, bindings) ->
      let env' = List.fold_left
        (fun e (vsym, term, mut) ->
          let term' = Env.normalize_term term env in
          if mut then
            Env.add_ref vsym (ref term') e
          else
            Env.add_log vsym term' e)
        env bindings
      in
      eval_cont cont env'

  | Ecut (goal, run_assert, next) ->
      begin
        match Env.get_rac_prover env with
        | None ->
            eval_cont next env
        | Some p ->
            let goal' = Env.normalize_term goal env in
            let task, task_neg, next_env = Env.build_task env goal' in

            if run_assert then (
              match run_assertion p task task_neg env with
              | Some true ->
                  Debug.dprintf debug_coma_prover "@[<hov 2> File %a,@ assertion passed:@ @[{ %a }@]@]@."
                    Loc.pp_position (List.hd goal'.t_locs) Pretty.print_term goal
              | Some false ->
                  execution_terminated "@[<hov 2> File %a,@ assertion failed:@ @[{ %a }@]@]@."
                    Loc.pp_position (List.hd goal'.t_locs) Pretty.print_term goal
              | None ->
                  record_event (Log_assertion_undecided goal')
            );
            eval_cont next next_env
      end

  | Ebox exp ->
      (* record_event (Log_info "Entering black box");*)
      eval_expr exp env

  | Ewox exp ->
      (* record_event (Log_info "Entering white box"); *)
      eval_expr exp env

  | Eany ->
      execution_terminated "any"

and eval_cont expr env =
  (* Corner case: for continuation of arity 0, evaluate the body
     instead of returning a closure. *)
  match eval_expr expr env with
  | Vlam (local_env, [], [], body) ->
      eval_cont body !local_env
  | Vfun (false, fn) ->
      fn env []
  | v ->
      v

and uncurry_app expr args =
  match expr with
  | Eapp(lhs, rhs) ->
      uncurry_app lhs (rhs :: args)

  | other ->
      other, args

and eval_app expr args env =
  match eval_expr expr env with
  | Vlam (local_env, largs, params, body) ->
      let alen = List.(length args + length largs) in
      let plen = List.length params in

      if alen = plen then (
        (* Total application, compute result *)
        Debug.dprintf debug_coma_state "@[eval app: total app@]@.";
        let args' = List.map2 (fun p a -> (p, a)) params args in
        eval_app_body !local_env (largs @ args') body env
      ) else if alen < plen then (
        (* Partial application, return new closure *)
        Debug.dprintf debug_coma_state "@[eval app: partial app@]@.";
        let (args', params') = combine_partial_lists params args in
        let args'' = Env.normalize_args args' env in
        Vlam (local_env, largs @ args'', params', body)
      ) else
        raise_bad_arity plen alen

  | Vfun (_, fn) ->
      fn env args

and eval_app_body local_env args body caller_env =
  let args' = Env.normalize_args args caller_env in
  let local_env' = Env.extend_with_args caller_env args' local_env in

  Debug.dprintf debug_coma_state
    "@[eval body `%a`@ with args @[{%a}@]@ in env @[{%a@]@]"
    Env.pp_coma body
    Env.pp_param_bindings args'
    Env.dprint_env local_env';

  match body with
  | Esym (hs, _) ->
      begin match Env.hfind hs local_env' with
      | Vlam (lam_env, [], lam_params, lam_body) ->
          Debug.dprintf debug_coma_state "eval_app_body : lambda@.";
          Debug.dprintf debug_coma_closures "@[closure env: @[{%a}@]@]@." Env.print_env !lam_env;
          let lam_args = List.map2 (fun (_, a) p -> (p, a)) args' lam_params in
          let lam_args' = Env.normalize_args lam_args local_env' in
          let lam_env' = Env.extend_with_args local_env' lam_args' !lam_env in
          Debug.dprintf debug_coma_closures "@[extended closure env: @[{%a}@]@]@." Env.print_env lam_env';
          eval_app_body lam_env' lam_args' lam_body local_env'

      | Vlam _ ->
          raise_internal_error "eval_app_body" "sub-lambda with args"

      | Vfun (_, fn) ->
          Debug.dprintf debug_coma_state "eval app body : primitive@.";
          let args' = List.map (fun (_, a) -> a) args' in
          Debug.dprintf debug_coma_state "@[Vfun(%a)@]@." (Pp.print_list Pp.comma Coma_syntax.PP.pp_arg) args';
          fn local_env' args'

      end
  | Elam (lam_params, lam_body) ->
      Debug.dprintf debug_coma_state "eval_app_body : elam@.";
      let lam_args = List.map2 (fun p (_, a) -> (p, a)) lam_params args in
      let lam_args' = Env.normalize_args lam_args caller_env in
      let lam_env = Env.extend_with_args local_env' lam_args' local_env' in
      eval_app_body lam_env lam_args' lam_body local_env'

  | _ ->
      Debug.dprintf debug_coma_state "eval_app_body : expr@.";
      eval_cont body local_env'


let env_from_defns (config:config) defns =
  let std_prims = Primitives.make_std config eval_cont in
  let lst_prims = Primitives.make_list config eval_cont in
  let prims = Mhs.union (fun _ _ a -> Some a) std_prims lst_prims in
  Env.make prims config defns

let find_from_name name env =
  match Env.find_hname name env with
  | Some lam ->
      lam
  | None ->
      raise_internal_error "find_from_name"
        (Format.sprintf "Unknown handler `%s`." name)

let pp_value fmt v =
  match v with
  | Vlam (_env,_paramargs,_params,_e) ->
      (* env ref * (param * argument) list * param list * expr *)
      Format.fprintf fmt "@[Vlam(...)@]"
  | Vfun _ ->
      Format.fprintf fmt "@[Vfun(...)@]"

let eval_main e env =
  try
    let v = eval_cont e env in
    execution_terminated "@[Execution terminated unexpectedly on value@ @[%a@]@]"
      pp_value v
  with
  | Execution_terminated -> get_log ()
