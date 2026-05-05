open Why3
open Term
open Coma_logic

(** The configuration informations for the interpreter. *)
type config = {
  conf_pm_std : Pmodule.pmodule;
    (** The pmodule of coma.Std, used to recognize primitives. *)
  conf_pm_lst : Pmodule.pmodule;
    (** The pmodule of coma.List, used to recognize primitives. *)
  conf_kn_std : Decl.known_map;
    (** The definitions in coma.Std *)
  conf_kn_lst : Decl.known_map;
    (** The definitions in coma.List *)
  conf_kn_mod : Decl.known_map;
    (** The definitions in the main input module *)
  conf_th_mod : Theory.theory;
    (** The theory of the main input module *)
  conf_why3_c : Whyconf.config;
    (** The Why3 configuration *)
  conf_why3_e : Why3.Env.env;
    (** The Why3 environment *)
  conf_rac_pv :
    (string * Why3.Driver.driver * Why3.Call_provers.resource_limits) option;
    (** The prover to use for checking assertions *)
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

(** The evaluation environment *)
type env

(** The values computed by the interpreter *)
type value =
  | Vlam of env ref * (param * argument) list * param list * expr
      (** [Vlam (local_env, args, params, body)] is a coma handler
          where [args] binds the already applied arguments to their corresponding parameters
          and [params] is the list of remaining parameters.
          Once [params] is empty, body can be evaluated in [local_env] extended with [args]. *)
  | Vfun of bool * (env -> argument list -> value)
      (** [Vfun (has_args, caml_fn)] is a primitive
          where [has_args] is true iff [caml_fn] takes at least one argument. *)


val find_from_name : string -> env -> value
(** [find_from_name name env] returns the value associated to [name] in [env] if there is one,
    otherwise raises Eval_error (None, Internal). *)

val env_from_defns : config -> defn Mhs.t -> env
(** [env_from_defns why3_env config defns] creates a new interpreter environment.
    For every definition [d] in [defns], if [d] is a primitive then its given body
    is shadowed by the internal implementation. *)

val eval_main : expr -> env -> log_event list
(** [eval_main e env] returns a log of the execution of expression [e]
    in environment [env] *)
