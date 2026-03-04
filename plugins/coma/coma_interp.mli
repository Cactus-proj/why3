open Why3
open Term
open Wstdlib
open Coma_logic

type eval_error =
  | EvalAny
  | Internal of string * string
  | BadArity of int * int
  | UnboundIdentifier of Ident.ident

and value =
  | Vmut of Ident.ident
  | Vterm of term
  | Vclosure of env ref * param list * expr
  | Vprimitive of (env -> argument list -> value)

and env


exception Eval_error of string option * eval_error

val string_of_error : string option -> eval_error -> string



val find_from_name : string -> env -> defn Mhs.t -> value

val env_from_defns :
(*
  Why3.Env.env -> (context * (bool * defn list) list * Pmodule.pmodule) Mstr.t -> env
*)
  Why3.Env.env -> Pmodule.pmodule -> defn Mhs.t -> env

val eval_expr : expr -> env -> value
