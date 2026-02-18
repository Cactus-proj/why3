
(*

open Why3

type value =
  | Vterm of Term.term
  | Vclosure of (environment -> value -> value) (* a voir *)

and environment = Term.Mvs value

let rec eval (env: environment) (e :expr) (l:args) : value
  match e with
    | Edef ... ->

*)

open Why3
open Term
open Coma_logic

type eval_error =
  | UnboundIdentifier of Ident.ident
  | IllTypedTerm of value * value

and logic =
  | Leps of term_bound
  | Lquant of quant * term_quant

and value =
  | VInt of Number.int_constant
  | VReal of Number.real_constant
  | VStr of string
  | VBool of bool
  | VLogic of logic
  | VMut of vsymbol
  | VTerm of term
  | VClosure of env * param list * expr
(*
  | VPredef (env -> param list -> expr -> value)
*)

and env = value Ident.Mid.t


let string_of_value_ty = function
  | VInt _ -> "int"
  | VReal _ -> "real"
  | VStr _ -> "string"
  | VBool _ -> "bool"
  | VLogic _ -> "<term>"
  | VMut _ -> "<vmut>"
  | VTerm _ -> "<vterm>"
  | VClosure _ -> "<fun>"

let string_of_error = function
  | UnboundIdentifier ident ->
      Format.sprintf "Unbound identifier %s." ident.Ident.id_string
  | IllTypedTerm (expected, given) ->
      Format.sprintf "Expected type %s, got %s." (string_of_value_ty expected) (string_of_value_ty given)

exception Eval_error of eval_error


let raise_unbound_identifier ident =
  raise (Eval_error (UnboundIdentifier ident))

let raise_ill_typed_term expected given =
  raise (Eval_error (IllTypedTerm (expected, given)))

let empty_env = Ident.Mid.empty

(*
let bind ident value env =
  (ident, ref value) :: env

let rec find ident env =
  !(find_ref ident env)

and find_ref ident env =
  try
    List.find (fun (id, _) -> Ident.id_equal id ident) env |> snd
  with Not_found ->
    raise_unbound_identifier ident
*)

(* TODO *)
(*
let update_closure_env ident new_env env =
  match find ident env with
  | VClosure (old_env, _, _) ->
      old_env := new_env
  | _ ->
      assert false
*)


(*
let rec eval_defn (hsym, _vsyms, params, body) env =
  (* TODO: What should we do with pre-writes ? *)
  bind hsym.hs_name (VClosure (ref env, params, body)) env

(* TODO *)
and eval_defns not_rec defs env =
  let env' = List.fold_right eval_defn defs env in
  if not not_rec then
    List.iter (fun (hsym, _, _, _) ->
      update_closure_env hsym.hs_name env' env')
      defs;
  env'
*)



let rec eval_expr expr env =
  match expr with
  | Esym (hsym, _) ->
      begin
        Format.eprintf "eval_expr: got handler symbol `%s`@." hsym.hs_name.id_string;
        try
          Ident.Mid.find hsym.hs_name env
        with Not_found -> raise_unbound_identifier hsym.hs_name
      end

  | Eapp (exp, arg) ->
      eval_app exp arg env

  | Elam (params, exp) ->
      assert false (* VClosure (ref env, params, exp) *)

  | Edef (next, not_rec, defs) ->
      assert false (*
      let env' = eval_defns not_rec defs env in
      eval_expr next env'
*)

  | Eset (next, assigns) ->
      assert false
        (*
      List.iter (eval_assign env) assigns;
      eval_expr next env
*)

  | Elet (next, bindings) ->
      let env' = List.fold_left eval_binding env bindings in
      eval_expr next env'

  | Ecut (_term, _assumes, next) ->
      (* Need to handle this case when dealing with rac *)
      eval_expr next env

  | Ebox exp ->
      (* Need to handle this case when dealing with rac *)
      eval_expr exp env

  | Ewox exp ->
      (* Need to handle this case when dealing with rac *)
      eval_expr exp env

  | Eany -> failwith "todo (Eany)" (* assert false *)

and eval_app expr arg env =
  match eval_expr expr env with
  | VClosure (env', params, body) ->
      begin match params with
      | hd :: [] ->
          (* Total application, compute result *)
          let env' = update_env arg hd env' in
          eval_expr body env'
      | hd :: tl ->
          (* Partial application, generate new closure *)
          let env' = update_env arg hd env' in
          VClosure (env', tl, body)
      | _ -> failwith "todo" (* Should be unreachable, check with PpT *)
      end
  | _ ->
      raise (Invalid_argument "Not a function")

and update_env arg param env =
  match arg, param with
  | At _, Pt _ -> failwith "TODO: At, See with PpT, how to handle types"

  | Av term, Pv vsym ->
      let value = VTerm term in
      Ident.Mid.add vsym.vs_name value env

  | Ar asym, Pr psym ->
      assert false
(* let r = find_ref asym.vs_name env in
      Ident.Mid.add psym.vs_name (VMut r) env *)

  | Ac cont, Pc (hsym, _, params) ->
      Ident.Mid.add hsym.hs_name (VClosure (env, params, cont)) env

  | _ -> failwith "todo: nice error message"

(*
and eval_assign env (vsym, term) =
  match find vsym.vs_name env with
  | VMut ref ->
      ref := eval_term env term
  | _ ->
      raise (Invalid_argument "not a reference")
*)

and eval_binding env (vsym, term, is_mut) =
  let value =
    if is_mut then  VTerm term (* record that is it mut ? *)
    else
      VTerm term
  in
  Ident.Mid.add vsym.vs_name value env

(*
and eval_term env term =
  match term.t_node with
  | Tvar vsym ->
      find vsym.vs_name env
  | Tconst (Constant.ConstInt i) ->
      VInt i
  | Tconst (Constant.ConstReal r) ->
      VReal r
  | Tconst (Constant.ConstStr s) ->
      VStr s
  | Tapp (_lsym, _args) ->
      failwith "todo Tapp"
  | Tif (t1, t2, t3) ->
      begin
        match eval_term env t1 with
        | VBool true ->
            eval_term env t2
        | VBool false ->
            eval_term env t3
        | v ->
            raise_ill_typed_term (VBool true) v
      end
  | Tlet (_t, _body) ->
      failwith "todo Tlet"
  | Tcase (_t, _cases) ->
      failwith "todo Tcase"
  | Teps _ ->
      failwith "todo Teps"
  | Tquant (_q, _t) ->
      failwith "todo Tquant"
  | Tbinop (_op, _t1, _t2) ->
      failwith "todo Tbinop"
  | Tnot _t ->
      failwith "todo Tnot"
  | Ttrue ->
      VBool true
  | Tfalse ->
      VBool false
*)



let rec eval_defn env_glob env (hsym, _vsyms, params, body) =
  (* TODO: What should we do with pre-writes ? *)
  Ident.Mid.add hsym.hs_name (VClosure (env_glob, params, body)) env

let eval_defns env (not_rec, defs) =
  assert not_rec; (* TODO *)
  List.fold_left (eval_defn env) env defs

let env_from_defns defns =
  List.fold_left eval_defns empty_env defns


let find_from_name name env =
  match
    Ident.Mid.fold
      (fun id v acc -> if id.id_string = name then (Some v) else acc)
      env None
  with
  | None -> raise Not_found
  | Some v -> v
