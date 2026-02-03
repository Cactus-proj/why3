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

type loc    = Loc.position
type attr   = Ptree.attr
type ident  = Ptree.ident
type qualid = Ptree.qualid

(** type expressions *)

type pty =
  | PTvar of ident              (** type variable *)
  | PTapp of qualid * pty list  (** type constuctor *)
  | PTtup of pty list           (** n-tuple *)
  | PTmap of pty * pty          (** mappping (arrow) *)
  | PTscp of qualid * pty       (** local scope *)
  | PTpar of pty                (** parentheses *)

(** patterns *)

(** expressions *)

type pexpr = {
  pexpr_desc: pexpr_desc;
  pexpr_loc : loc;
}

and pexpr_desc =
  | PEconst of Constant.constant
  | PEident of qualid
  | PEif    of pcond * pexpr * pexpr
  | PEapp   of pexpr * pexpr

and pcond =
  | PCexpr  of pexpr

and pfun = {
  pf_ident : ident;
  pf_params: pparam list;
  pf_cast  : pfcast;
  pf_spec  : pspec list;
  pf_body  : pexpr;
}

and pparam = pbinder

and pbinder = ident * pty

and pfcast =
  | PFCnone
  | PFCtype of pty
  | PFCbind of pbinder list

and pspec =
  | PSrequires of pcond
  | PSensures  of pcond
  | PSvariant  of pexpr list

type pdecl =
  | PDfun of pfun

type pfile =
  pdecl list
