(********************************************************************)
(*                                                                  *)
(*  The Why3 Verification Platform   /   The Why3 Development Team  *)
(*  Copyright 2010-2025 --  Inria - CNRS - Paris-Saclay University  *)
(*                                                                  *)
(*  This software is distributed under the terms of the GNU Lesser  *)
(*  General Public License version 2.1, with the special exception  *)
(*  on linking described in file LICENSE.                           *)
(********************************************************************)

open Why3
open Ident
open Ty
open Term

(** {1 Type Syntax Trees for Coma Expressions}

Also includes the VC generator functions

*)

(** handler symbols *)
type hsymbol = private {
  hs_name : ident;
}

module Mhs : Extmap.S with type key = hsymbol
module Shs : Extset.S with module M = Mhs
module Hhs : Exthtbl.S with type key = hsymbol
module Whs : Weakhtbl.S with type key = hsymbol

val hs_compare : hsymbol -> hsymbol -> int
val hs_equal : hsymbol -> hsymbol -> bool
val hs_hash : hsymbol -> int

val create_hsymbol : preid -> hsymbol

(** {2 Coma expressions} *)

(** parameters of handlers *)
type param =
  | Pt of tvsymbol
  (** type parameter *)
  | Pv of vsymbol
  (** data parameter *)
  | Pr of vsymbol
  (** reference parameter *)
  | Pc of hsymbol * vsymbol list * param list
  (** [Pc h vl pl] is the continuation parameter with name [h],
      pre-writes [vl] and arguments [pl] *)

(** expressions *)
type expr =
  | Esym of hsymbol * Loc.position list
  (** [Esym h l] is the invocation of the handler [h]. (TODO document the role of [l]) *)
  | Eapp of expr * argument
  (** [Eapp e a] is the application of [e] to argument [a] *)
  | Elam of param list * expr
  (** [Elam pl e] is the lambda-abstraction, i.e. an anonymous handler *)
  | Edef of expr * bool * defn list
  (** [Edef e b defl] is a set of definition, followed by [e]. If [b]
      is true then the definitions are direct, that is not recursive,
      otherwise there are mutually recursive.  *)
  | Eset of expr * (vsymbol * term) list
  (** [Eset e [(x1,t1); ... ; (xk,tk)]] denotes the parallel
      assignment of variables [xi] to [ti] followed by [e] *)
  | Elet of expr * (vsymbol * term * bool) list
  (** [Elet e [(x1,t1,b1); ... ; (xk,tk,bk)]] denotes the parallel
      binding of variables [xi] to [ti] followed by [e], where [bi] is
      true when [xi] is mutable *)
  | Ecut of term * bool * expr
  (** [Ecut t true e] is the expression that asserts [t], followed by
      e. [Ecut t false e] assumes [t] followed by [e] *)
  | Ebox of expr
  (** [Ebox e] is a black-box barrier over [e] *)
  | Ewox of expr
  (** [Ewox e] is a white-box barrier over [e] *)
  | Eany
  (** [Eany] is the angelic non-deterministic expression *)

(** arguments of handler applications *)
and argument =
  | At of ty
  (** type argument *)
  | Av of term
  (** data argument *)
  | Ar of vsymbol
  (** reference argument *)
  | Ac of expr
  (** continuation argument *)

(** definitions *)
and defn = hsymbol * vsymbol list * param list * expr
  (** The tuple [(h,vl,pl,b)] denotes the definition of handler [h]
      with pre-writes [vl], parameters [pl] and body [b] *)

(** {2 VC generation} *)

val debug_slow : Debug.flag

type context

val c_empty : context

val c_getkn : context -> Decl.known_map

val c_known : context -> Decl.known_map -> context

val c_merge : context -> context -> context (* c_merge old new *)

val vc_expr : context -> expr -> term

val vc_defn : context -> bool -> defn list -> context * (hsymbol * term) list

val vc_spec : context -> hsymbol ->
                                (Why3.Ident.preid * vsymbol list * term) list
