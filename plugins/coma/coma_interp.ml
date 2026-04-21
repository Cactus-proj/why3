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
  conf_why3_config : Whyconf.config;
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
      Debug.set_flag debug_coma_normalize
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

  and env =
    { h_env : value Mhs.t;               (* closures and primitives *)
      t_env : ty Mtv.t;
      l_env : term Mvs.t;                 (* terms *)
      r_env : term ref Mvs.t;             (* references *)
      r_eng : Reduction_engine.engine;
      th_env: Theory.theory;
      why3_env : Why3.Env.env;
      task_env : Why3.Task.task;
      task_subst : term Mvs.t}

  type t = env

  let reduction_engine_params =
    Reduction_engine.{
      compute_defs = true;
      compute_builtin = true;
      compute_def_set = Sls.empty;
      compute_max_quantifier_domain = 10
    }

  let make_engine env config =
    let decl =
      Decl.(
        merge_known config.conf_kn_std @@
        merge_known config.conf_kn_lst config.conf_kn_mod)
    in
    Reduction_engine.create reduction_engine_params env decl

  let make_henv env defns prims =
    Mhs.fold (fun hs (_, _, pl, b) e ->
      if Mhs.mem hs e then
        e
      else
        Mhs.add hs (Vlam (env, [], pl, b)) e)
    defns prims

  let empty_env why3_env config = {
    h_env = Mhs.empty;
    t_env = Mtv.empty;
    l_env = Mvs.empty;
    r_env = Mvs.empty;
    r_eng = make_engine why3_env config;
    th_env= config.conf_th_mod;
    why3_env = why3_env;
    task_env = Task.use_export None config.conf_th_mod;
    task_subst = Mvs.empty
  }
      (* let task = None in
      let task = Task.use_export task (Env.get_theory env) in
 *)
  let make why3_env prims config defns =
    init_debug_flags ();
    let dummy = ref (empty_env why3_env config) in
    let res = {
      h_env = make_henv dummy defns prims;
      t_env = Mtv.empty;
      l_env = Mvs.empty;
      r_env = Mvs.empty;
      r_eng = make_engine why3_env config;
      th_env= config.conf_th_mod;
      why3_env = why3_env;
      task_env = Task.use_export None config.conf_th_mod;
      task_subst = Mvs.empty
      } in
    dummy := res;
    res


(** {2 Pretty-printing} *)


  let pp_type_bindings fmt (tvsym, ty) =
    Format.fprintf fmt "@[%a ->@ %a@]"
      Pretty.print_tv tvsym
      Pretty.print_ty ty

  let pp_bindings fmt (vsym, term) =
    Format.fprintf fmt "@[%a ->@ %a@]"
      Pretty.print_vs vsym
      Pretty.print_term term

  let pp_bindings2 fmt (param, arg) =
    Format.fprintf fmt "@[%a ->@ %a@]"
      Coma_syntax.PP.pp_param param
      Coma_syntax.PP.pp_arg arg

  let pp_bindings3 fmt (vsym, rt) =
    pp_bindings fmt (vsym, !rt)

  let pp_vclosure fmt id args params body =
    Format.fprintf fmt "@[<hv 4> (let %a @[%a@] @[%a@] = %a@]@."
    Coma_syntax.PP.pp_hs id
    (Pp.print_list Pp.space pp_bindings2) args
    (Pp.print_list Pp.space Coma_syntax.PP.pp_param) params
    (if Debug.test_flag debug_coma_raw
      then Coma_syntax.PPraw.pp_expr
      else Coma_syntax.PP.pp_expr)
    body

  let pp_closure fmt = function
    | (id, Vlam (_, args, params, body)) -> (* TODO: print env *)
        pp_vclosure fmt id args params body
    | (id, Vfun _) ->
        Format.fprintf fmt "@[<hv 4> (let %a = <primitive>)@]@."
          Coma_syntax.PP.pp_hs id

  let print_types fmt { t_env; _ } =
    Format.fprintf fmt "@[(types): {@ @[<hv 4>%a@]@]@.}@."
      (Pp.print_list Pp.comma pp_type_bindings)
      (Mtv.bindings t_env)

  let print_terms fmt { l_env; _ } =
    Format.fprintf fmt "@[(terms): {@ @[<hv 4>%a@]@]@.}@."
      (Pp.print_list Pp.comma pp_bindings)
      (Mvs.bindings l_env)

  let print_handlers fmt { h_env; _ } =
    Format.fprintf fmt "@[<hv 2>(handlers): {@ @[<hv 4>%a@]@]@.}@."
      (Pp.print_list Pp.space pp_closure)
      (Mhs.bindings h_env)

  let print_refs fmt { r_env; _ } =
    Format.fprintf fmt "@[<hv2>(references): {@ @[<hv 4>%a@]@]@.}@."
      (Pp.print_list Pp.space pp_bindings3)
      (Mvs.bindings r_env)

  let dprint_env fmt env =
    begin
      if Debug.test_flag debug_coma_env then
        (print_types fmt env;
         print_terms fmt env;
         print_refs fmt env)
      else
        Format.fprintf fmt ""
    end;
    begin
      if Debug.test_flag debug_coma_handlers then
        print_handlers fmt env
      else
        Format.fprintf fmt ""
    end

  let print_state expr env =
    if Debug.test_flag debug_coma_state then
      begin
        Debug.dprintf debug_coma_state "@[evaluating expression:@ %a@ %s@ %a@]@."
          (if Debug.test_flag debug_coma_raw
            then Coma_syntax.PPraw.pp_expr
            else Coma_syntax.PP.pp_expr)
          expr
          (if Debug.test_flag debug_coma_env then "in environment: " else "")
          dprint_env env
      end

  let get_subst { t_env; l_env; r_env } =
    t_env,
    Mvs.union
      (fun _ _ _ -> raise_internal_error "get_subst" "Symbol appears both in l_env and r_env")
      l_env
      (Mvs.map (!) r_env)


  let get_theory {th_env} = th_env
  let get_task {task_env} = task_env
  let get_task_subst {task_subst} = task_subst
  let get_why3env {why3_env} = why3_env
  let normalize_term term env =
    Debug.dprintf debug_coma_normalize "@[About to normalize term @[%a@]@ in type env @[%a@]@ and env @[%a@]@ and ref env @[%a@]@."
      Pretty.print_term term print_types env print_terms env print_refs env;
    let res = Reduction_engine.normalize ~limit:1000 env.r_eng (get_subst env) term in
    Debug.dprintf debug_coma_normalize "@[Normalized term is @[%a@]@]@."
      Pretty.print_term res;
    res

  let normalize_args args env =
    let extend env = function
      | Pt tvsym, At ty ->
          { env with t_env = Mtv.add tvsym ty env.t_env }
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

  let update_task env term vsym =
    let type_subst, _ = get_subst env in
    let term_subst = get_task_subst env in
    let term_subst = Mvs.add vsym term term_subst in
    let id = Ident.id_clone vsym.vs_name in
    let vs_ty = Ty.ty_inst type_subst vsym.vs_ty in
    let lsym = Term.create_fsymbol id [] vs_ty in
    let term_subst = Mvs.add vsym (Term.t_app lsym [] (Some vs_ty)) term_subst in
    let t' =  Term.t_ty_subst type_subst term_subst term in
    let task = Task.add_logic_decl (get_task env) [Decl.make_ls_defn lsym [] t'] in
    task, term_subst


  let extend_with_args args env =
    let extend env = function
      | Pt tvsym, At ty ->
          { env with t_env = Mtv.add tvsym ty env.t_env }
      | Pv vsym, Av term ->
        let l_env = Mvs.add vsym term env.l_env in
        let task, task_subst = update_task { env with l_env = l_env} term vsym in
          { env with
            l_env = l_env;
            task_env  = task;
            task_subst = task_subst}
      | Pr psym, Ar asym ->
          begin match Mvs.find_opt asym env.r_env with
          | Some rt ->
              let r_env = Mvs.add psym rt env.r_env in
              let task, task_subst = update_task { env with r_env = r_env} ((!) rt) psym in
              { env with
                r_env = r_env;
                task_env  = task;
                task_subst = task_subst}
          | None ->
              raise_unbound_ref asym
          end
      | (Pc (hsym, _, params), Ac expr) ->
          { env with
            h_env = Mhs.add hsym (Vlam (ref env, [], params, expr)) env.h_env }
      | p, a ->
          raise_bad_application p a
    in
    List.fold_left extend env args



  let add_log vsym term env =
    let term = normalize_term term env in
    let l_env = Mvs.add vsym term env.l_env in
    let task, task_subst = update_task { env with l_env = l_env} term vsym in
    { env with
      l_env = l_env;
      task_env  = task;
      task_subst = task_subst}

  let add_ref vsym term env =
    let term = normalize_term term env in
    let r_env = Mvs.add vsym (ref term) env.r_env in
    let task, task_subst = update_task { env with r_env = r_env} term vsym in
    { env with
      r_env = r_env;
      task_env  = task;
      task_subst = task_subst}

  let add_lam local_env hsym args params body env =
    { env with
      h_env = Mhs.add hsym (Vlam (local_env, args, params, body)) env.h_env }

  let hfind hsym env =
    match Mhs.find_opt hsym env.h_env with
    | Some (Vlam (lenv, args, params, body)) ->
        Vlam (lenv, args, params, body)
    | Some (Vfun (ha, fn)) ->
        Vfun (ha, fn)
    | None ->
        raise_unbound_handler hsym

  let rfind vsym env =
    match Mvs.find_opt vsym env.r_env with
    | Some rt ->
        rt
    | None ->
        raise_unbound_ref vsym

  let find_hname name { h_env; _ } =
    Mhs.fold_left (fun acc hsym lam ->
      if hsym.hs_name.Ident.id_string = name then
        Some lam
      else
        acc)
    None h_env

  let fold_term fn acc { l_env; r_env } =
    let acc' = Mvs.fold_left fn acc l_env in
    Mvs.fold_left (fun a v r -> fn a v !r) acc' r_env
  [@@ocaml.warning "-32"] (* TODO remove this *)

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
                          let env' = Env.extend_with_args [(Pv ph, Av h); (Pv pt, Av t)] !local_env in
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



(** {2 Interpretation engine} *)
(* TO DELETE
let build_task env term =
      let task = None in
      let task = Task.use_export task (Env.get_theory env) in
      let type_subst, term_subst = Env.get_subst env in
      let task, term_subst = Env.fold_term
        (fun (task, term_subst) vsym t ->
          let id = Ident.id_clone vsym.vs_name in
          let lsym = Term.create_fsymbol id [] vsym.vs_ty in
          let term_subst = Mvs.add vsym (Term.t_app lsym [] (Some vsym.vs_ty)) term_subst in
          let t' =  Term.t_ty_subst type_subst term_subst t in
          let task = Task.add_logic_decl task [Decl.make_ls_defn lsym [] t'] in
          (task, term_subst)) (task, term_subst) env
      in
      Debug.dprintf debug_coma_task "@[task is:@%a@]@." Pretty.print_task task;
      let subst_goal = Term.t_ty_subst type_subst term_subst term in
      Debug.dprintf debug_coma_task "@[The term: %a @became after substitution :%a @]@."
      Pretty.print_term term  Pretty.print_term subst_goal;
      let goal_id = Decl.create_prsymbol (Ident.id_fresh "goal") in
      let task = Task.add_prop_decl task Decl.Pgoal goal_id subst_goal in
      Debug.dprintf debug_coma_task "@[task is:@ %a@]@." Pretty.print_task task;
      task, subst_goal  *)

let call_provers task subst_goal env =
      let goal_id = Decl.create_prsymbol (Ident.id_fresh "goal") in
      let task_goal = Task.add_prop_decl task Decl.Pgoal goal_id subst_goal in
      (* reads the default config file *)
      let config : Whyconf.config = Whyconf.init_config None in
      (* the [main] section of the config file *)
      let main : Whyconf.main = Whyconf.get_main config in
      (* all the provers detected, from the config file *)
      (* let provers : Whyconf.config_prover Whyconf.Mprover.t =
        Whyconf.get_provers config in *)
      (* default resource limits *)
      let limits =
        Call_provers.{empty_limits with
                      limit_time = Whyconf.timelimit main;
                      limit_mem = Whyconf.memlimit main } in
      let fp = Whyconf.parse_filter_prover "Alt-Ergo" in
      let provers = Whyconf.filter_provers config fp in
      if Whyconf.Mprover.is_empty provers then begin
          Debug.dprintf debug_coma_prover "Prover Alt-Ergo not installed or not configured@.";
          false
      end
      else begin
        (* One prover named Alt-Ergo in the config file, pick one random *)
         let alt_ergo = snd (Whyconf.Mprover.max_binding provers) in
        (* loading the Alt-Ergo driver *)
        let alt_ergo_driver : Driver.driver =
          try
            Driver.load_driver_for_prover main (Env.get_why3env env) alt_ergo
          with e ->
            Debug.dprintf debug_coma_prover "Failed to load driver for alt-ergo: %a@."
              Exn_printer.exn_printer e;
            exit 1 in
        (* END{getdriver} *)

        (* BEGIN{callprover} *)
        (* calls Alt-Ergo *)
        let result : Call_provers.prover_result =
          Call_provers.wait_on_call
            (Driver.prove_task
              ~limits
              ~config:main
              ~command:alt_ergo.Whyconf.command
              alt_ergo_driver
              task_goal) in

        (* prints Alt-Ergo answer *)
        Debug.dprintf debug_coma_prover "@[On task @[%a@], Alt-Ergo answers %a@]@." Pretty.print_term subst_goal
        (Call_provers.print_prover_result ?json:None) result;

        match result.Call_provers.pr_answer with
          | Call_provers.Valid   -> true
          | Call_provers.Invalid -> false
          | _                    ->
            (*Calling prover on negation of goal to try to prove it*)
            let subst_goal_neg = Term.t_not subst_goal in
            let task_goal_neg = Task.add_prop_decl task Decl.Pgoal goal_id subst_goal_neg in
            let result : Call_provers.prover_result =
            Call_provers.wait_on_call
              (Driver.prove_task
                ~limits
                ~config:main
                ~command:alt_ergo.Whyconf.command
                alt_ergo_driver
                task_goal_neg) in
            (* prints Alt-Ergo answer *)
            Debug.dprintf debug_coma_prover "@[On task @[%a@], Alt-Ergo answers %a@]@." Pretty.print_term subst_goal_neg
            (Call_provers.print_prover_result ?json:None) result;
            match result.Call_provers.pr_answer with
              | Call_provers.Valid   -> false
              | Call_provers.Invalid -> true
              | _                    -> false
      end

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

  | Eapp (exp, arg) ->
      eval_app exp arg env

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
      List.map  (fun (vsym, term) -> (vsym, Env.normalize_term term env)) assigns |>
      List.iter (fun (vsym, term) -> (Env.rfind vsym env) := term);

      eval_cont cont env

  | Elet (cont, bindings) ->
      let bindings' =
        List.map
          (fun (vsym, term, mut) -> (vsym, Env.normalize_term term env, mut))
          bindings
      in
      let env' =
        List.fold_left
          (fun e (vsym, term, mut) ->
            if mut then
              Env.add_ref vsym term e
            else
              Env.add_log vsym term e)
          env bindings'
      in
      eval_cont cont env'

  | Ecut (term, _assumes, next) ->
      let t = Env.normalize_term term env in
      begin
        if t_equal t t_true then
          Debug.dprintf debug_coma_state "@[<hov 2>File %a,@ assertion passed:@ @[{ %a }@]@]@."
            Loc.pp_position (List.hd term.t_locs) Pretty.print_term term
        else if t_equal t t_false then
          execution_terminated "@[<hov 2>File %a,@ assertion failed:@ @[{ %a }@]@]@."
            Loc.pp_position (List.hd term.t_locs) Pretty.print_term term
        else
          record_event (Log_assertion_undecided term)
      end;
      (* let task = Env.get_task env in
      let type_subst, _ = Env.get_subst env in
      let subst_goal = Term.t_ty_subst type_subst (Env.get_task_subst env) term in
      let passed = call_provers task subst_goal env in
      if passed then begin
        let goal_proven = Decl.create_prsymbol (Ident.id_fresh "proved") in
        let task = Task.add_prop_decl task Decl.Paxiom goal_proven subst_goal in
        let env' = { env with Env.task_env = task } in
        eval_expr next env'
      end
      else *)
      eval_expr next env

  | Ebox exp ->
      (*      record_event (Log_info "Entering black box");*)
      eval_expr exp env

  | Ewox exp ->
      (*      record_event (Log_info "Entering white box"); *)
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

and eval_app expr arg env =
  match eval_expr expr env with
  | Vlam (local_env, args, [p], body) ->
      (* Total application, compute result *)
      Debug.dprintf debug_coma_state "eval app : total app@.";
      eval_app_body !local_env ((p, arg) :: args) body env

  | Vlam (local_env, args, ph::pt, body) ->
      (* Partial application, compute new closure *)
      Debug.dprintf debug_coma_state "eval app : partial app@.";
      Vlam (local_env, (ph, arg) :: args, pt, body)

  | Vfun (_, fn) ->
      Debug.dprintf debug_coma_state "eval app: primitive@.";
      fn env [arg]

  | _ ->
      raise_bad_arity 0 1

and eval_app_body local_env args body env =
  let args' = Env.normalize_args args env in
  let new_env = Env.extend_with_args args' env in
  Debug.dprintf debug_coma_state "eval body `%a` in env {%a}@."
    (if Debug.test_flag debug_coma_raw
      then Coma_syntax.PPraw.pp_expr
      else Coma_syntax.PP.pp_expr)
    body
    (if Debug.test_flag debug_coma_env then
      fun fmt env -> Env.dprint_env fmt env
    else
      fun fmt _ -> Format.fprintf fmt "..."
    ) new_env;

  match body with
  | Esym (hs, _) ->
      begin match Env.hfind hs new_env with
      | Vlam (local_env2, [], params, body2) ->
          Debug.dprintf debug_coma_state "eval_app_body : lambda@.";
          let args2 = List.map2 (fun (_, a) p -> (p, a)) args params in
          let args2' = Env.normalize_args args2 new_env in
          let env' = Env.extend_with_args args2' !local_env2 in
          eval_app_body !local_env2 args2' body2 env'

      | Vlam _ ->
          raise_internal_error "eval_app_body" "sub-lambda with args"

      | Vfun (_, fn) ->
          Debug.dprintf debug_coma_state "eval app body : primitive@.";
          let args' = List.map (fun (_, a) -> a) args in
          fn new_env args'

      end
  | Elam (params, body') ->
      let args2 = List.map2 (fun p (_, a) -> (p, a)) params args in
      let args2' = Env.normalize_args args2 new_env in
      let env' = Env.extend_with_args args2' local_env in
      eval_cont body' env'

  | _ ->
      eval_cont body new_env


let env_from_defns why3_env config defns =
  let std_prims = Primitives.make_std config eval_cont in
  let lst_prims = Primitives.make_list config eval_cont in
  let prims = Mhs.union (fun _ _ a -> Some a) std_prims lst_prims in
  Env.make why3_env prims config defns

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
