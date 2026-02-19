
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

module Env = Ident.Mid

type eval_error =
  | UnboundIdentifier of Ident.ident
  | IllTypedTerm of value * value
  | BadArity of int * int

and logic =
  | Leps of term_bound
  | Lquant of quant * term_quant

and value =
  | VMut of vsymbol
  | VTerm of term
  | VClosure of env * param list * expr
  | VPrimitive of (env -> argument list -> value)

and env = value Env.t


let string_of_value_ty = function
  | VMut _ -> "<vmut>"
  | VTerm _ -> "<vterm>"
  | VClosure _ -> "<fun>"
  | VPrimitive _ -> "<primitive>"

let string_of_error = function
  | UnboundIdentifier ident ->
      Format.sprintf "Unbound identifier %s." ident.Ident.id_string
  | IllTypedTerm (expected, given) ->
      Format.sprintf "Expected type %s, got %s." (string_of_value_ty expected) (string_of_value_ty given)
  | BadArity (expected, given) ->
      Format.sprintf "Handler with arity %d called with %d arguments." expected given

exception Eval_error of eval_error
exception Eval_finished of term option


let halt_execution () =
  raise (Eval_finished None)

let halt_execution_with term =
  raise (Eval_finished (Some term))

let raise_unbound_identifier ident =
  raise (Eval_error (UnboundIdentifier ident))

let raise_ill_typed_term expected given =
  raise (Eval_error (IllTypedTerm (expected, given)))

let raise_bad_arity expected given =
  raise (Eval_error (BadArity (expected, given)))

let empty_env = Env.empty

let make_primitives eval_expr =
  let extract_cont = function
    | Ac expr ->
        expr
    | Ar _ ->
        failwith "make_primitives: todo how to handle this?"
    | _ ->
        failwith "make_primitives: todo error message"
  in
  let _halt env = function
    | [] ->
        halt_execution ()
    | l ->
        raise_bad_arity 0 (List.length l)
  in
  let _fail env = function
    | [] ->
        halt_execution_with Term.t_false
    | l ->
        raise_bad_arity 0 (List.length l)
  in
  let _if env = function
    | _cond :: _then :: _else :: [] ->
        begin match eval_expr (extract_cont _cond) env with
        | VTerm term when term.t_node = Ttrue ->
            eval_expr (extract_cont _then) env

        | VTerm term when term.t_node = Tfalse ->
            eval_expr (extract_cont _else) env

        | _ ->
            failwith "todo: make_primitives"
        end
    | l ->
        raise_bad_arity 3 (List.length l)
  in
  let _exit env = function
    | [e] ->
        begin match eval_expr (extract_cont e) env with
        | VTerm { t_node = Tconst (Constant.ConstInt i); _ } ->
            halt_execution_with (Term.t_int_const i.il_int)
        | _ ->
            failwith "todo: make_primitives"
        end
    | l ->
        raise_bad_arity 1 (List.length l)
  in
  let _print_int env = function
    | n :: cont :: [] ->
        begin match eval_expr (extract_cont n) env with
        | VTerm { t_node = Tconst (Constant.ConstInt i); _ } ->
            print_string (BigInt.to_string i.il_int);
            eval_expr (extract_cont cont) env
        | _ ->
            failwith "make_primitives: todo error message"
        end
    | l ->
        raise_bad_arity 2 (List.length l)
  in
  let _print_bool env = function
    | n :: cont :: [] ->
        begin match eval_expr (extract_cont n) env with
        | VTerm { t_node = Ttrue; _ } ->
            print_string "true";
            eval_expr (extract_cont cont) env

        | VTerm { t_node = Tfalse; _ } ->
            print_string "false";
            eval_expr (extract_cont cont) env

        | _ ->
            failwith "make_primitives: todo error message"
        end
    | l ->
        raise_bad_arity 2 (List.length l)
  in
  let _print_newline env = function
    | [cont] ->
        print_endline "";
        eval_expr (extract_cont cont) env
    | l ->
        raise_bad_arity 1 (List.length l)
  in
  [
    ("halt", VPrimitive _halt);
    ("fail", VPrimitive _fail);
    ("if", VPrimitive _if);
    ("exit", VPrimitive _exit);
    ("print_int", VPrimitive _print_int);
    ("print_bool", VPrimitive _print_bool);
    ("print_newline", VPrimitive _print_newline);
  ]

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
          Env.find hsym.hs_name env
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
      | _ -> failwith "todo" (* check with PpT *)
      end
  | VPrimitive closure ->
      closure env [arg] (* TODO *)
  | _ ->
      raise (Invalid_argument "Not a function")

and update_env arg param env =
  match arg, param with
  | At _, Pt _ -> failwith "TODO: At, See with PpT, how to handle types"

  | Av term, Pv vsym ->
      let value = VTerm term in
      Env.add vsym.vs_name value env

  | Ar asym, Pr psym ->
      assert false
(* let r = find_ref asym.vs_name env in
      Env.add psym.vs_name (VMut r) env *)

  | Ac cont, Pc (hsym, _, params) ->
      Env.add hsym.hs_name (VClosure (env, params, cont)) env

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
  Env.add vsym.vs_name value env

(* TODO: Better way to do this *)
and primitives () = make_primitives eval_expr


let rec eval_defn env_glob env (hsym, _vsyms, params, body) =
  (* TODO: What should we do with pre-writes ? *)
  Env.add hsym.hs_name (VClosure (env_glob, params, body)) env

let eval_defns env (not_rec, defs) =
  assert not_rec; (* TODO *)
  List.fold_left (eval_defn env) env defs

let env_from_defns defns =
  List.fold_left eval_defns empty_env defns


let find_from_name name env =
  match
    Env.fold
      (fun id v acc -> if id.id_string = name then (Some v) else acc)
      env None
  with
  | None -> raise Not_found
  | Some v -> v
