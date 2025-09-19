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

type attr   = Ptree.attr
type ident  = Ptree.ident
type qualid = Ptree.qualid

(** type expressions *)

type pty =
  | PTvar of ident              (** type variable *)
  | PTapp of qualid * pty list  (** type constuctor *)
  | PTtup of root_pty list      (** n-tuple *)
  | PTmap of pty * pty          (** mappping (arrow) *)
  | PTscp of qualid * pty       (** local scope *)
  | PTpar of pty                (** parentheses *)

and root_pty = {
  rty_pty: pty;                 (** value type *)
  rty_ghs: bool;                (** ghost status *)
  rty_ref: bool;                (** mutability *)
}

(** patterns *)
