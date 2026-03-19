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
  | UnboundRef of vsymbol
  | UnboundTerm of vsymbol
  | UnboundHandler of hsymbol
  | BadApplication of string * string
  | Stuck of string
  | AssertionFailed of string

exception Eval_error of string option * eval_error
exception Eval_finished of term option

val string_of_error : string option -> eval_error -> string



type env

type value =
  | Vlog of term
  | Vref of term ref
  | Vlam of env ref * (param * argument) list * param list * expr
  | Vfun of (env -> argument list -> value)





val find_from_name : string -> env -> value

val env_from_defns :
(*
  Why3.Env.env -> (context * (bool * defn list) list * Pmodule.pmodule) Mstr.t -> env
*)
  Why3.Env.env -> config -> defn Mhs.t -> env

val eval_expr : expr -> env -> value
