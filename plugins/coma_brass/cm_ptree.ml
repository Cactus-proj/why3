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
  | PTunsupported                      (* FIXME: remove constructor           *)
  | PTvar of ident                     (** type variable                      *)
  | PTapp of qualid * pty list         (** type constuctor                    *)
  | PTtup of pty list                  (** n-tuple                            *)
  | PTmap of pty * pty                 (** mappping (arrow)                   *)
  | PTscp of qualid * pty              (** local scope                        *)
  | PTpar of pty                       (** parentheses                        *)

(** patterns *)

(** expressions *)
type pexpr = {
  pexpr_desc: pexpr_desc;
  pexpr_loc : loc;
}

(** expression kinds *)
and pexpr_desc =
  | PEunsupported                      (* FIXME: remove constructor           *)
  | PEconst of Constant.constant
  | PEident of qualid
  | PEif    of pcond   * pexpr * pexpr
  | PEapp   of pexpr   * pexpr         (* FIXME: [pexpr list]?                *)
  | PEwhere of pexpr   * pfun list
  | PEfunin of pfun    * pexpr
  | PEletin of pbinder * pexpr * pexpr
  | PEcast  of pexpr   * pcast         (** type cast                          *)
  | PEqual  of qualid  * pexpr         (** expression under scope             *)
  | PEtup   of pexpr list

(** binding boolean expressions *)
and pcond =
  | PCunsupported                      (* FIXME: remove constructor           *)
  | PCexpr  of pexpr
  | PCwhere of pcond * pfun list

(** function prototype *)
and pproto = {
  pp_ident : ident;
  pp_params: pparam list;
  pp_cast  : pcast;
  pp_spec  : pspec list;
}

(** function definition *)
and pfun = {
  pf_proto: pproto;
  pf_body : pexpr;
}

(** function parameters *)
and pparam =
  | PPunsupported                      (* FIXME: remove constructor           *)
  | PPpat of ppat
  | PPtup of ident list * pty (* * spec list *)
  (* TODO: initial argument                     *)
  (* TODO: let-binding                          *)
  (* TODO: HO parameter with(out) initial value *)

(* patterns *)
and ppat =
  | PPunsupported                      (* FIXME: remove constructor           *)
  | PPwild
  | PPident of ident
  | PPqual  of qualid * ppat
  | PPtup   of ppat list
  | PPor    of ppat list
  | PPcast  of ppat * pty
  | PPapp   of qualid * ppat list

(** ident-type pairs *)
and pbinder = ident * pty

(** type casts *)
and pcast =
  | PCunsupported                      (* FIXME: remove constructor           *)
  | PCnone                             (** inferred                           *)
  | PCtype of pty                      (** types only                         *)
  | PCbind of pbinder list             (** identifiers and types              *)

(** function contracts *)
and pspec =
  | PSunsupported                      (* FIXME: remove constructor           *)
  | PSrequires of pcond
  | PSensures  of pcond
  | PSvariant  of pexpr list

(** top-level declarations *)
type pdecl =
  | PDunsupported                      (* FIXME: remove constructor           *)
  | PDfun of pfun list                 (** mutually recursive function defs   *)
  | PDabs of pproto                    (** function declaration               *)

type pfile =
  pdecl list
