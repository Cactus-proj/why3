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

(** {2 Error handling} *)

type eval_error =
  | Internal of string * string
  | BadArity of int * int
  | UnboundRef of vsymbol
  | UnboundTerm of vsymbol
  | UnboundHandler of hsymbol
  | BadApplication of string * string

exception Eval_error of string option * eval_error

val string_of_error : string option -> eval_error -> string

(** {2 Log of execution} *)

type log_event =
  | Log_terminate of string
  | Log_assertion_undecided of Term.term
  | Log_output of Term.term
  | Log_info of string

val pp_log_event : Format.formatter -> log_event -> unit

(** {2 Execution engine} *)

type env

type value =
  | Vlog of term
  | Vref of term ref
  | Vlam of env ref * (param * argument) list * param list * expr
  | Vfun of bool * (env -> argument list -> value)


val find_from_name : string -> env -> value

val env_from_defns :
  Why3.Env.env -> config -> defn Mhs.t -> env

val eval_main : expr -> env -> log_event list
(** [eval_main e env] returns a log of the execution of expression [e]
    in environment [env] *)
