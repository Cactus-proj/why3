open Why3
open Term
open Coma_logic

exception Eval_error of string

type env

val empty_env : env

type value =
  | VRef of value ref
  | VTerm of term
  | VUnit
  | VClosure of env ref * param list * expr


val eval_defn : defn -> env -> env

val eval_expr : expr -> env -> value
