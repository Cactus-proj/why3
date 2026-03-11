open Why3
open Term
open Coma_logic

type config = {
  conf_pm_std : Pmodule.pmodule;
  conf_pm_lst : Pmodule.pmodule;
  conf_kn_std : Decl.known_map;
  conf_kn_lst : Decl.known_map;
  conf_kn_mod : Decl.known_map;
}

type eval_error =
  | EvalAny
  | Internal of string * string
  | BadArity of int * int
  | UnboundIdentifier of Ident.ident
  | Stuck of string

exception Eval_error of string option * eval_error
exception Eval_finished of term option

let string_of_error hname error =
  let prefix = match hname with
    | Some hname ->
        Format.sprintf "In handler \"%s\": " hname
    | None ->
        ""
  in
  match error with
  | EvalAny ->
      Format.sprintf "%s Tried to evaluate \"any\"." prefix
  | BadArity (expected, given) ->
      Format.sprintf "%s Handler with arity %d called with %d arguments." prefix expected given
  | Internal (fname, msg) ->
      Format.sprintf "Internal error (in \"%s\"): %s" fname msg
  | UnboundIdentifier ident ->
      Format.sprintf "%s Unbound identifier %s." prefix ident.Ident.id_string
  | Stuck s ->
      Format.sprintf "Evaluation stuck: %s" s

let halt_execution () =
  raise (Eval_finished None)

let halt_execution_with term =
  raise (Eval_finished (Some term))

let raise_eval_any ?hname () =
  raise (Eval_error (hname, EvalAny))

let raise_bad_arity ?hname expected given =
  raise (Eval_error (hname, BadArity (expected, given)))

let raise_internal_error fname msg =
  raise (Eval_error (None, Internal (fname, msg)))

let raise_unbound_identifier ?hname ident =
  raise (Eval_error (hname, UnboundIdentifier ident))

let cannot_decide msg t =
  Format.kasprintf
    (fun s -> raise (Eval_error (None, Stuck s)))
    "@[cannot decide@ %s@ on term@ @[%a@]@]" msg Pretty.print_term t


module Env = struct
  module VEnv = Ident.Mid
  module TEnv = Mvs

  type value =
    | Vmut of vsymbol
    | Vterm of term
    | Vclosure of env ref * param list * expr
    | Vprimitive of (env -> argument list -> value)

  and env = {
    v_env : value VEnv.t;
    t_env : term TEnv.t;
    r_eng : Reduction_engine.engine;
  }

  type t = env

  let debug_coma_env =
    Debug.register_flag
            "coma_ienv"
            ~desc:"Coma@ debug@ logs@ also@ prints@ interpreter@ environment@ informations."
  let debug_coma_closures =
    Debug.register_flag
            "coma_iclosures"
            ~desc:"Coma@ debug@ logs@ also@ prints@ known@ closures@."
  let debug_coma_state =
    Debug.register_flag
            "coma_istate"
            ~desc:"Print@ Coma@ interpreter@ state."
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


  let init_flags () =
   if Debug.test_flag debug_coma_verbose || Debug.test_flag debug_coma_verbose2 then
      begin
        Debug.set_flag debug_coma_env;
        Debug.set_flag debug_coma_closures;
        Debug.set_flag debug_coma_state;
        Debug.set_flag debug_coma_prim;
        Debug.set_flag debug_coma_normalize
      end;
    if Debug.test_flag debug_coma_verbose then
      begin
        Debug.set_flag debug_coma_raw;
      end

  let reduction_engine_params =
    Reduction_engine.{
      compute_defs = true;
      compute_builtin = true;
      compute_def_set = Sls.empty; (* TODO? *)
      compute_max_quantifier_domain = 10
    }

  let make_engine env config =
    let decl =
      Decl.(
        merge_known config.conf_kn_std @@
        merge_known config.conf_kn_lst config.conf_kn_mod)
    in
    Reduction_engine.create reduction_engine_params env decl

  let make why3_env prims config =
    init_flags ();
    { v_env = prims;
      t_env = TEnv.empty;
      r_eng = make_engine why3_env config }

  let get_closures { v_env } =
    List.filter_map
      (function
        | (id, Vclosure (env, params, body)) ->
            Some (id, `Closure (env, params, body))
        | (id, Vprimitive _) ->
            Some (id, `Primitive)
        | _ ->
            None)
      (VEnv.bindings v_env)

  let pp_binding fmt (vsym, term) =
    Format.fprintf fmt "@[%a ->@ %a@]"
      Pretty.print_vs vsym
      Pretty.print_term term

  let pp_vclosure fmt id _env params body =
    Format.fprintf fmt "@[<hv 4> (let %s @[%a@] = %a)@]@."
      id.Ident.id_string
      (Pp.print_list Pp.space Coma_syntax.PP.pp_param) params
      Coma_syntax.PP.pp_expr body

  let pp_closure fmt = function
    | (id, `Closure (env, params, body)) ->
        pp_vclosure fmt id env params body
    | (id, `Primitive) ->
        Format.fprintf fmt "@[<hv 4> (let %s = <primitive>@]@." id.Ident.id_string

  let print_terms fmt { t_env; _ } =
    Format.fprintf fmt "@[(terms): {@ @[<hv 4>%a@]@]@.}@."
      (Pp.print_list Pp.comma pp_binding)
      (TEnv.bindings t_env)

  let print_closures fmt env =
    Format.fprintf fmt "@[<hv 2>(closures): {@ @[<hv 4>%a@]@]@.}@."
      (Pp.print_list Pp.space pp_closure)
      (get_closures env)

  let dprint_env fmt env =
    begin
      if Debug.test_flag debug_coma_env then
        print_terms fmt env
      else
        Format.fprintf fmt ""
    end;
    begin
      if Debug.test_flag debug_coma_closures then
        print_closures fmt env
      else
      Format.fprintf fmt ""
    end

  let mem ident { v_env ; _ } =
    VEnv.mem ident v_env

  let find ?hname ident { v_env; _ } =
    match VEnv.find_opt ident v_env with
    | Some value ->
        value
    | None ->
        raise_unbound_identifier ?hname ident

  let normalize_term term env =
    Debug.dprintf debug_coma_normalize "@[About to normalize term @[%a@]@ in env @[%a@].@."
      Pretty.print_term term print_terms env;
    let res = Reduction_engine.normalize ~limit:1000 env.r_eng env.t_env term in
    Debug.dprintf debug_coma_normalize "@[Normalized term is @[%a@]@]@."
      Pretty.print_term res;
    res

  let add ident value env  =
    { env with v_env = (VEnv.add ident value env.v_env) }

  let add_term vsym term env =
    let term = normalize_term term env in
    let v_env = VEnv.add vsym.vs_name (Vterm term) env.v_env in
    let t_env = TEnv.add vsym term env.t_env in
    { env with v_env; t_env }

  let update_term vsym term env =
    let t_env = TEnv.remove vsym env.t_env in
    let t_env = TEnv.add vsym term t_env in
    let v_env = VEnv.add vsym.vs_name (Vterm term) env.v_env in
    { env with v_env; t_env }

  let _fold f { v_env; _ } a =
    VEnv.fold f v_env a

  let _map fn env =
    { env with v_env = (VEnv.map fn env.v_env) }

  let update_closure ident env =
    match VEnv.find_opt ident env.v_env with
    | Some (Vclosure (renv, _, _)) ->
        renv := env
    | Some _ ->
        raise_internal_error "Env.update_closure"
          (Format.sprintf "Handler \"%s\" was not compiled to a closure" ident.Ident.id_string)
    | _ ->
        raise_internal_error "Env.update_closure"
          (Format.sprintf "Handler \"%s\" was not found in the environment" ident.Ident.id_string)

  let union env1 env2 =
    let keep_most_recent _ _a b = Some b in
    let v_env = VEnv.union keep_most_recent env1.v_env env2.v_env in
    let t_env = TEnv.union keep_most_recent env1.t_env env2.t_env in
    { v_env; t_env; r_eng = env2.r_eng }
end



type env = Env.t

type value = Env.value =
  | Vmut of vsymbol
  | Vterm of term
  | Vclosure of env ref * param list * expr
  | Vprimitive of (env -> argument list -> value)


module Primitives =
  struct
    let eval_arg eval_cont env = function
        | At _ ->
            failwith "internal error: primitive applied to type argument (At)"
        | Av term ->
            Vterm term
        | Ar vsym ->
            Env.find vsym.vs_name env
        | Ac expr ->
            eval_cont expr env

    let extract_closure eval_expr env arg =
      match eval_arg eval_expr env arg with
      | Vclosure (e, p, b) ->
          (e, p, b)
      | _ ->
          raise_internal_error "extract_closure" "Not a closure"

    let rec extract_int_from_term fname env = function
      | Vterm { t_node = Tconst (Constant.ConstInt i); _ } ->
          i.Number.il_int
      | Vterm { t_node = Tvar vsym; _ } ->
          extract_int_from_term fname env (Env.find vsym.vs_name env)
      | _ ->
          raise_internal_error fname "function applied to non-integer argument"

    let extract_term = function
      | Vterm term ->
          term
      | _ ->
          raise_internal_error "primitive:extract_term" "Expected a term"

    let make_std config eval_cont =
      let eval_arg = eval_arg eval_cont in
      let _halt _env = function
        | [] ->
            halt_execution ()
        | l ->
            raise_bad_arity ~hname:"Stdlib.halt" 0 (List.length l)
      in
      let _fail _env = function
        | [] ->
            halt_execution_with Term.t_false
        | l ->
            raise_bad_arity ~hname:"Stdlib.fail" 0 (List.length l)
      in
      let rec _if env = function
        | cond :: _then :: _else :: [] ->
            let t =
              Env.normalize_term (extract_term (eval_arg env cond)) env
            in
            if t_equal t t_bool_true
            then eval_arg env _then
            else if t_equal t t_bool_false
                then eval_arg env _else
                else cannot_decide "condition of `if` handler" t
        | l when List.length l < 3 ->
            Vprimitive (fun env args -> _if env (l @ args))
        | l ->
            raise_bad_arity ~hname:"Stdlib.if" 3 (List.length l)
      in
      let _exit env = function
        | [e] ->
            let i =
              extract_int_from_term "Stdlib.exit" env @@ eval_arg env e
            in
            halt_execution_with (Term.t_int_const i)
        | l ->
            raise_bad_arity ~hname:"Stdlib.exit" 1 (List.length l)
      in
      let rec _print_term hname =
        fun env -> function
          | n :: cont :: [] ->
              let i =
                Env.normalize_term (extract_term (eval_arg env n)) env
              in
              if Debug.test_flag Env.debug_coma_prim then
                Debug.dprintf Env.debug_coma_prim "@[(%s):@ %a@ %a@]@." hname Env.dprint_env env Pretty.print_term i
              else
                Format.printf "@[%a@]" Pretty.print_term i;
              eval_arg env cont
          | n :: [] ->
              Vprimitive (fun env cont -> _print_term hname env (n :: cont))
          | l ->
              raise_bad_arity ~hname 2 (List.length l)
      in
      let _print_newline env = function
        | [cont] ->
            if Debug.test_flag Env.debug_coma_prim then
              Debug.dprintf Env.debug_coma_prim "@[(print_newline):@ %a@]@." Env.dprint_env env
            else
              Format.printf "@.";
            eval_arg env cont
        | l ->
            raise_bad_arity ~hname:"Stdlib.print_newline" 1 (List.length l)
      in
      List.fold_left
        (fun acc (name,prim) ->
           let hs = Coma_typing.find_hs config.conf_pm_std [name] in
           Ident.Mid.add hs.hs_name prim acc)
        Ident.Mid.empty
        [
          ("halt", Vprimitive _halt);
          ("fail", Vprimitive _fail);
          ("if", Vprimitive _if);
          ("exit", Vprimitive _exit);
          ("print_int", Vprimitive (_print_term "print_int"));
          ("print_bool", Vprimitive (_print_term "print_bool"));
          ("print_string", Vprimitive (_print_term "print_string"));
          ("print_any", Vprimitive (_print_term "print_any"));
          ("print_newline", Vprimitive _print_newline);
        ]

    let merge_args_params params args env=
      List.fold_left2
        (fun env p a ->
            match p with
            | Pv vsym ->
                Env.add_term vsym a env
            | _ ->
                raise_internal_error "merge_args_params" "Expected Pv")
        env
        params
        args

    let make_list config eval_cont =
      let rec _unList env = function
        | [_; lst; onCons; onNil] ->
            let lst = extract_term (eval_arg eval_cont env lst) in
            begin
              (* Beware: the following magic trick only works because
                 we know the shape of lists. It won't work for arbitrary
                 ADT's. *)
              match (Env.normalize_term lst env).t_node with
              | Tapp (_, [h; t]) ->
                let (e, p, b) = extract_closure eval_cont env onCons in
                assert (List.length p = 2);
                let e = merge_args_params p [h; t] !e in
                eval_cont b e
              | Tapp (_, []) ->
                let (e, p, b) = extract_closure eval_cont env onNil in
                assert (p <> []);
                eval_cont b !e
              | _ ->
                raise_internal_error "unList" "Wrong shape"
            end

        | l when List.length l < 4 ->
            Vprimitive (fun env cont -> _unList env (l@cont))
        | l ->
            raise_bad_arity ~hname:"List.unList" 4 (List.length l)
      in
      List.fold_left
        (fun acc (name,prim) ->
          let hs = Coma_typing.find_hs config.conf_pm_lst [name] in
          Ident.Mid.add hs.hs_name prim acc)
        Ident.Mid.empty
        [
          ("unList", Vprimitive _unList);
        ]
  end

let print_state expr env =
  if Debug.test_flag Env.debug_coma_state then
    begin
      Debug.dprintf Env.debug_coma_state "@[evaluating expression:@ %a@ %s@ %a@]@."
        (if Debug.test_flag Env.debug_coma_raw then Coma_syntax.PPraw.pp_expr else Coma_syntax.PP.pp_expr)
        expr
        (if Debug.test_flag Env.debug_coma_env then "in environment: " else "")
        Env.dprint_env env
    end

let rec _eval_defns ?(prims = []) glob_env _ (_context, defns, pmod) =
  let nmod = (Pmodule.mod_name pmod).Ident.id_string in
  List.fold_left
    (fun env (not_rec, defn) ->
        if not_rec then
          eval_defns_not_rec ~prims ~nmod env env defn
        else
          eval_defns_rec ~prims ~nmod env env defn)
    glob_env defns

and eval_defns_not_rec ?(prims = []) ?(nmod = "") env_glob env defns =
  List.fold_left (eval_defn ~prims ~nmod env_glob) env defns

and eval_defns_rec ?(prims = []) ?(nmod = "") env_glob env defns =
  (* First evaluate the definitions "as is", building an environment that contains every handler *)
  let env' = List.fold_left (eval_defn ~prims ~nmod env_glob) env defns in
  (* Then we update our closures with the final environment *)
  List.iter ( fun ({ hs_name; _ }, _, _, _) -> Env.update_closure hs_name env' ) defns;
  env'

and eval_defn ?(prims = []) ?(nmod = "") env_glob env (hsym, _vsyms, params, body) =
  ignore nmod;
  (* TODO: What should we do with pre-writes ? *)
  match List.assoc_opt hsym.hs_name.Ident.id_string prims with
  (*| Some (prim) when nmod = "Stdlib" ->
      Env.add hsym.hs_name prim env *)
  | Some prim ->
      Env.add hsym.hs_name prim env (* TODO: We want to do this only when evaluating an Stdlib's handler. *)
  | _ ->
      Env.add hsym.hs_name (Vclosure (ref env_glob, params, body)) env

(* TODO: add scope for better error messages ? *)
and eval_expr expr env =
  print_state expr env;
  match expr with
  | Esym (hsym, _) ->
      Env.find hsym.hs_name env

  | Eapp (exp, arg) ->
      let hname = try_get_hname exp in
      eval_app ?hname exp arg env

  | Elam (params, exp) ->
      Vclosure (ref env, params, exp)

  | Edef (cont, not_rec, defs) ->
      let env' = if not_rec then
        eval_defns_not_rec env env defs
      else
        eval_defns_rec env env defs
      in
      eval_cont cont (Env.union env env')

  | Eset (cont, assigns) ->
      let env' = List.fold_left eval_assign env assigns in
      eval_cont cont env'

  | Elet (cont, bindings) ->
      let env' = List.fold_left eval_binding env bindings in
      eval_cont cont env'

  | Ecut (_term, _assumes, next) ->
      (* Need to handle this case when dealing with rac *)
      eval_expr next env

  | Ebox exp ->
      (* Need to handle this case when dealing with rac *)
      eval_expr exp env

  | Ewox exp ->
      (* Need to handle this case when dealing with rac *)
      eval_expr exp env

  | Eany ->
      raise_eval_any ()

and eval_cont expr env =
  match eval_expr expr env with
  | Vclosure (e, [], body) ->
      (* Corner case: for continuations of arity 0, evaluate the body
         instead of returning a closure. *)
      eval_expr body !e
  | v ->
      v

and eval_app ?(hname = "<closure>") expr arg env =
  (* Debug.dprintf Env.debug_coma_env "eval_app handler `%s` in env {%a}@." hname Env.print_terms env; *)
  match eval_expr expr env with
  | Vclosure (env', _params, (Esym(sym, _) as cont)) ->
      (* _params are supposted to be the same as the ones of `sym`. *)
      (* TODO: This is ugly as hell *)
      eval_app ~hname:sym.hs_name.Ident.id_string cont arg (Env.union !env' env)
  | Vclosure (env', params, body) ->
      begin match params with
      | hd :: [] ->
          (* Total application, compute result *)
          let env' = update_env arg hd env !env' in
          Debug.dprintf Env.debug_coma_state "eval body `%a` in env {%a}@."
            (if Debug.test_flag Env.debug_coma_raw
              then Coma_syntax.PPraw.pp_expr
              else Coma_syntax.PP.pp_expr)
            body
            (if Debug.test_flag Env.debug_coma_env then
              fun fmt env -> Env.dprint_env fmt env
            else
              fun fmt _ -> Format.fprintf fmt "..."
            ) env';
          eval_expr body env'
      | hd :: tl ->
          (* Partial application, generate new closure *)
          Debug.dprintf Env.debug_coma_state "eval app : partial app@.";
          let env' = update_env arg hd env !env' in
          Vclosure (ref env', tl, body)
      | _ ->
          raise_internal_error "eval_app" "Applied 0-arity closure"
      end
  | Vprimitive closure ->
      Debug.dprintf Env.debug_coma_state "eval app : primitive@.";
      closure env [arg]
  | _ ->
      raise_bad_arity ~hname 0 1

and eval_assign env (vsym, term) =
  match Env.find vsym.vs_name env with
  | Vmut vsym ->
      Env.update_term vsym term env
  | _ ->
      raise_internal_error "eval_assign" "Assignation over non-ref value"

and eval_binding env (vsym, term, mut) =
  if mut then
    (* Creating a mutable value is a bit trickier, since a ref is stored as (Vmut vs),
       where `vs` must be a known identifier binded to the "pointed value".
       We therefore need to register two values: first a "normal" value, identified
       by a fresh ident, then a Vmut that will store said ident. *)
    let tmp_id = Term.create_vsymbol (Ident.id_fresh "__mut__interp__") vsym.vs_ty in
    Env.(
       add_term tmp_id term env               (* register the "pointed" value *)
    |> add_term vsym (Term.t_var tmp_id)      (* also update the term environment, for normalization *)
    |> add vsym.vs_name (Vmut tmp_id))        (* then the mutable value *)
  else
    Env.add vsym.vs_name (Vterm term) env

and update_env arg param global_env local_env =
  let string_of_arg = function
    | `A (At _) | `P (Pt _) -> "type argument"
    | `A (Av _) | `P (Pv _) -> "data argument"
    | `A (Ar _) | `P (Pr _) -> "reference argument"
    | `A (Ac _) | `P (Pc _) -> "continuation argument"
  in
  let env = Env.union global_env local_env in
  match param, arg with
  | Pt _, At _ ->
      env
  | Pv vsym, Av term ->
      Env.add_term vsym term env
  | Pr psym, Ar asym ->
      Env.add psym.vs_name (Vmut asym) env   (* TODO: check this *)
  | Pc (hsym, _, params), Ac cont ->
      Env.add hsym.hs_name (Vclosure (ref env, params, cont)) env

  | _, _ ->
      raise_internal_error "update_env"
        (Format.sprintf "Expected %s, got %s" (string_of_arg (`P param)) (string_of_arg (`A arg)))
(*
and eval_binding env (vsym, term, is_mut) =
  let value =
    if is_mut then  VTerm term (* record that is it mut ? *)
    else
      VTerm term
  in
  Env.add vsym.vs_name value env |> ignore; *)

and try_get_hname = function
  | Esym (hsym, _) ->
      Some (hsym.hs_name.Ident.id_string)

  | Eapp (expr, _) ->
      try_get_hname expr

  | Elet _ | Elam _ | Edef _ | Eset _ | Ecut _ | Ebox _ | Ewox _ | Eany ->
      None

(*
and eval_assign env (vsym, term) =
  match find vsym.vs_name env with
  | VMut ref ->
      ref := eval_term env term
  | _ ->
      raise (Invalid_argument "not a reference")
*)




let env_from_defns why3_env config defns =
  let std_prims = Primitives.make_std config eval_cont in
  let list_prims = Primitives.make_list config eval_cont in
  let prims = Ident.Mid.union (fun _ _ a -> Some a) list_prims std_prims in
  let env_glob = ref (Env.make why3_env prims config) in
  let env =
    Mhs.fold (fun hs (_hs,_wr,pl,b) env ->
        if Env.mem hs.hs_name env then env else
        Env.add hs.hs_name (Vclosure (env_glob, pl, b)) env
      )
      defns !env_glob
  in
  env_glob := env;
  env


let find_from_name name env defs =
  match
    Mhs.fold
      (fun hs d acc -> if hs.hs_name.Ident.id_string = name then (Some d) else acc)
      defs None
  with
  | None -> raise Not_found
  | Some (_h,_wr,pl,b) -> Vclosure (ref env,pl,b)
