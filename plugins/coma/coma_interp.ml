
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

exception Eval_error of string

type value =
  | VRef of value ref
  | VTerm of term
  | VUnit
  | VClosure of env ref * param list * expr

and env = (Ident.ident * value ref) list

let empty_env = []

let bind ident value env =
  (ident, ref value) :: env

let rec find ident env =
  !(find_ref ident env)

and find_ref ident env =
  try
    List.find (fun (id, _) -> Ident.id_equal id ident) env |> snd
  with Not_found -> 
    raise (Eval_error (Format.sprintf "Can't find identifier %s in environment" ident.Ident.id_string))

(* TODO *)
let update_closure_env ident new_env env =
  match find ident env with
  | VClosure (old_env, _, _) ->
      old_env := new_env
  | _ ->
      assert false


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



and eval_expr expr env =
  match expr with
  | Esym (hsym, _) ->
      find hsym.hs_name env

  | Eapp (exp, arg) ->
      eval_app exp arg env

  | Elam (params, exp) ->
      VClosure (ref env, params, exp)

  | Edef (next, not_rec, defs) ->
      let env' = eval_defns not_rec defs env in
      eval_expr next env'

  | Eset (next, assigns) ->
      List.iter (eval_assign env) assigns;
      eval_expr next env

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

and eval_app expr arg env=
  match eval_expr expr env with
  | VClosure (env', params, body) ->
      begin match params with
      | hd :: [] ->
          (* Total application, compute result *)
          let env' = update_env arg hd !env' in
          eval_expr body env'
      | hd :: tl ->
          (* Partial application, generate new closure *)
          let env' = update_env arg hd !env' in
          VClosure (ref env', tl, body)
      | _ -> failwith "todo" (* Should be unreachable, check with PpT *)
      end
  | _ ->
      raise (Invalid_argument "Not a function")

and update_env arg param env =
  match arg, param with
  | At _, Pt _ -> failwith "TODO: At, See with PpT, how to handle types"

  | Av term, Pv vsym -> bind vsym.vs_name (VTerm term) env

  | Ar asym, Pr psym ->
      let r = find_ref asym.vs_name env in
      bind psym.vs_name (VRef r) env

  | Ac cont, Pc (hsym, _, params) -> bind hsym.hs_name (VClosure (ref env, params, cont)) env

  | _ -> failwith "todo: nice error message"

and eval_assign env (vsym, term) =
  match find vsym.vs_name env with
  | VRef ref ->
      ref := VTerm term
  | _ ->
      raise (Invalid_argument "not a reference")

and eval_binding env (vsym, term, is_ref) =
  let term =
    if is_ref then
      VRef (ref (VTerm term))
    else
      VTerm term
  in
  bind vsym.vs_name term env
