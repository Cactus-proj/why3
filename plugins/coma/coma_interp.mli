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
  | VMut of vsymbol
  | VTerm of term
  | VClosure of env * param list * expr

and env


exception Eval_error of eval_error

val string_of_error : eval_error -> string


val empty_env : env

val find_from_name : string -> env -> value

val env_from_defns : (bool * defn list) list -> env

val eval_expr : expr -> env -> value
