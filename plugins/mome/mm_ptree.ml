(********************************************************************)
(*                                                                  *)
(*  The Why3 Verification Platform   /   The Why3 Development Team  *)
(*  Copyright 2010-2026 --  Inria - CNRS - Paris-Saclay University  *)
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
  | PTmap of pty * pty                 (** mapping (arrow)                    *)
  | PTscp of qualid * pty              (** local scope                        *)
  | PTpar of pty                       (** parentheses                        *)

(** expressions *)
type pexpr =
  { pe_desc : pexpr_desc;              (** expression kind                    *)
    pe_loc  : loc;                     (** location in source file            *)
    pe_ats  : attr list; }             (** attributes                         *)

(** expression kinds *)
and pexpr_desc =
  | PEunsupported                      (* FIXME: remove constructor           *)
  | PEconst  of Constant.constant      (** constants                          *)
  | PEident  of qualid                 (** (qualified) identifiers            *)
  | PEif     of pcond * pexpr * pexpr  (** if-then-else                       *)
  | PEapp    of pexpr * pexpr          (** application                        *)
  | PEwhere  of pexpr * pfun list      (** where-definition                   *)
  | PEfunin  of pfun list * pexpr      (** local function definition          *)
  | PEletin  of poutdefs * pexpr       (** local outcome definition           *)
  | PEcast   of pexpr * pcast          (** type cast                          *)
  | PEqual   of qualid * pexpr         (** expression under scope             *)
  | PEout    of ident * pexpr list     (** empty string is normal outcome     *)
  | PEtup    of pexpr list             (** tuples                             *)
  | PEseq    of pexpr list             (** sequence                           *)
  | PEwhile  of pcond * pspec list * pexpr
  | PEtry    of pexpr * poutdefs       (** try-with                           *)
  | PEforall of ppat list * pexpr      (** universal quantifier               *)
  | PEexists of ppat list * pexpr      (** existential quantifier             *)
  | PEassert of pcond * pexpr          (** assertion                          *)
  | PEassume of pcond * pexpr          (** hypothesis                         *)

(** outcome definition list *)
and poutdefs = (pout * pexpr) list

(** binding boolean expressions *)
and pcond =
  | PBunsupported                      (* FIXME: remove constructor           *)
  | PBexpr  of pexpr                   (** boolean expression                 *)
  | PBwhere of pcond * pfun list       (** local function definition          *)

(** function prototype *)
and pproto =
  { pp_ident : ident;                  (** function name                      *)
    pp_params: parg list;              (** parameters                         *)
    pp_cast  : pcast;                  (** return type                        *)
    pp_spec  : pspec list; }           (** function contract                  *)

(** function definition *)
and pfun =
  { pf_proto: pproto;                  (** function prototype                 *)
    pf_body : pexpr; }                 (** function body                      *)

(** function parameters *)
and parg =
  | PAunsupported                      (* FIXME: remove constructor           *)
  | PApat  of ppat                     (** pattern                            *)
  | PAtup  of ppat list * pty * ppat_spec list
  | PAinit of pout * pexpr             (** initial argument                   *)
  | PAqual of qualid * parg            (** argument under scope               *)
  (* TODO: let-binding *)                         
  (* TODO: HO parameter with(out) initial value *)

(** outcomes *)
and pout =
  | POunsupported                      (* FIXME: remove constructor           *)
  | POpat   of ppat                    (** normal outcome                     *)
  | POnamed of ident * parg list * ppat_spec list (** named outcome           *)
  | POor    of pout list               (** outcome list                       *)

(** patterns *)
and ppat =
  | PPunsupported                      (* FIXME: remove constructor           *)
  | PPwild                             (** wildcard                           *)
  | PPident of ident                   (** variable                           *)
  | PPqual  of qualid * ppat           (** pattern under scope                *)
  | PPtup   of ppat list               (** tuple                              *)
  | PPor    of ppat list               (** alternatives                       *)
  | PPcast  of ppat * pty              (** type cast                          *)
  | PPapp   of qualid * ppat list      (** constructor                        *)
  | PPspec  of ppat * ppat_spec list   (** specification                      *)
  | PPghost of ppat                    (** ghost pattern                      *)
  | PPref   of ppat                    (** references                         *)

(** pattern specification *)
and ppat_spec =
  | PWwhen of pcond                    (** when-clause                        *)
  | PWwith of (pout * pexpr) list      (** local outcome definition           *)

(** type casts *)
and pcast =
  | PCunsupported                      (* FIXME: remove constructor           *)
  | PCnone                             (** inferred                           *)
  | PCtype of pty                      (** types only                         *)
  | PCbind of (ppat * pty) list        (** identifiers and types              *)

(** function contracts *)
and pspec =
  | PSunsupported                      (* FIXME: remove constructor           *)
  | PSexpects of pcond                 (** precondition                       *)
  | PSensures of pcond                 (** postcondition                      *)
  | PSvariant of pexpr                 (** recursive function variant         *)

(** loop specification *)
and ploop_spec =
  | PLinvariant of pexpr               (** invariant                          *)
  | PLvariant   of pexpr               (** variant                            *)

(** top-level declarations *)
type pdecl =
  | PDunsupported                      (* FIXME: remove constructor           *)
  | PDfun of pfun list                 (** mutually recursive function defs   *)
  | PDabs of pproto                    (** function declaration               *)
  | PDmod of ident * pdecl list        (** module                             *)

(** source file *)
type pfile =
  pdecl list
