(********************************************************************)
(*                                                                  *)
(*  The Why3 Verification Platform   /   The Why3 Development Team  *)
(*  Copyright 2010-2025 --  Inria - CNRS - Paris-Saclay University  *)
(*                                                                  *)
(*  This software is distributed under the terms of the GNU Lesser  *)
(*  General Public License version 2.1, with the special exception  *)
(*  on linking described in file LICENSE.                           *)
(*                                                                  *)
(********************************************************************)

open Why3
open Wstdlib
open Ident
open Ty

(** entry and exit points

    represents both input and output signatures for functions/outcomes *)
type entry = param list                (** parameters                         *)

(** continuation parameters *)
and param =
  { cp_kind  : param_kind;             (** parameter kind                     *)
    cp_ghost : bool; }                 (** ghost status                       *)

and param_kind =
  | Ptype of tvsymbol                  (** type parameter                     *)
  | Pterm of ty                        (** term parameter                     *)
  | Pcont of entry                     (** cont parameter                     *)

(** function symbols

    functions have a single entry point [fs_entr] for their arguments,
    and multiple exit points [fs_exit], indexed by the outcome name *)
type fsymbol =
  { fs_name  : ident;                  (** function name                      *)
    fs_entry : entry;                  (** input                              *)
    fs_exit  : entry Mid.t; }          (** outcomes                           *)

(** program variables *)
type vsymbol =
  { vs_name   : ident;                 (** name                               *)
    vs_type   : ty;                    (** type                               *)
    vs_ghost  : bool;                  (** ghost                              *)
    vs_lvalue : bool; }                (** l-value                            *)

(** patterns *)
type pattern =
  | Pvar of vsymbol                    (** variable                           *)
  | Papp of fsymbol * pattern list     (** application                        *)
  | Palt of pattern list               (** alternatives                       *)

(** expressions *)
type expr =
  { e_desc : expr_desc;                (** expression kind                    *)
    e_type : entry Mid.t; }            (** outcomes                           *)

(** expression kinds *)
and expr_desc =
  | Evar of vsymbol                    (** variables                          *)
  | Ecst of Constant.constant          (** constants                          *)
  | Eapp of fsymbol * expr list        (** function application               *)
  | Eask of expr * branch list         (** ask-with                           *)
  | Eset of pattern * expr             (** assignments                        *)
  | Eght of expr                       (** ghost expressions                  *)
  | Erep of fsymbol * expr list        (** outcome raise                      *)
(*
  | Ecnd of expr * expr * expr         (** if-then-else                       *)
  | Elet of pattern * expr * expr      (** local definitions                  *)
*)

(** filtering branches *)
and branch = ident * pattern * expr    (** outcome, pattern, body             *)

(* utilities *)
let create_fsym name args outs : fsymbol =
  { fs_name = id_register name; fs_entry = args; fs_exit = Mid.of_list outs }

let create_vsym name ty ghost mut : vsymbol =
  { vs_name = id_register name; vs_type = ty; vs_ghost = ghost; vs_lvalue = mut }

let ts_ptr : tysymbol =
  let tv = create_tvsymbol @@ id_fresh "a" in
  let id = id_fresh @@ op_prefix "&" in
  create_tysymbol id [tv] NoDef

let ty_ptr (t : ty) : ty = ty_app ts_ptr [t]

let os_normal : ident = id_register (id_fresh "")
