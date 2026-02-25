open Why3
open Term
open Wstdlib
open Coma_logic

type eval_error =
  | EvalAny
  | Internal of string * string
  | BadArity of int * int
  | UnboundIdentifier of Ident.ident

and logic =
  | Leps of term_bound
  | Lquant of quant * term_quant

and value =
  | VMut of vsymbol
  | VTerm of term
  | VClosure of env ref * param list * expr
  | VPrimitive of (env -> argument list -> value)

and env


exception Eval_error of string option * eval_error

val string_of_error : string option -> eval_error -> string


val empty_env : env

val find_from_name : string -> env -> value

val env_from_defns : (context * (bool * defn list) list * Pmodule.pmodule) Mstr.t -> env

val eval_expr : expr -> env -> value
