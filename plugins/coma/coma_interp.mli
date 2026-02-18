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
  | VRef of value ref
  | VClosure of env ref * param list * expr

and env


exception Eval_error of eval_error

val string_of_error : eval_error -> string


val empty_env : env


val eval_defn : defn -> env -> env

val eval_expr : expr -> env -> value
