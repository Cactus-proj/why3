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

(** slices *)
type slice =
  { sl_linc: bool;                     (** LHS included (if false, excluded)  *)
    sl_rise: bool;                     (** step is +1   (if false, -1)        *)
    sl_rexc: bool; }                   (** RHS excluded (if false, included)  *)

(** type expressions *)
type pty =
  | PTunsupported                      (* FIXME: remove constructor           *)
  | PTvar of ident                     (** type variable                      *)
  | PTapp of qualid * pty list         (** type constuctor                    *)
  | PTtup of pty list                  (** n-tuple                            *)
  | PTmap of pty * pty                 (** mapping (arrow)                    *)
  | PTscp of qualid * pty              (** local scope                        *)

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
  | PEif     of pexpr * pexpr * pexpr  (** if-then-else                       *)
  | PEapp    of pexpr * pexpr          (** application                        *)
  | PEchain  of pexpr list             (** relation chain: e1 o1 e2 o2 ... en *)
  | PEfield  of pexpr * qualid         (** field access                       *)
  | PEwhere  of pexpr * pintr list     (** where-definition                   *)
  | PEletin  of pintr list * pexpr     (** local definition                   *)
  | PEupdate of pexpr * (qualid * pexpr) list  (** record construction/update *)
  | PEslice  of pexpr option * slice * pexpr option  (** from, slice, to      *)
  | PEaccess of pexpr * pexpr * pexpr list  (** container,accessor,index list *)
  | PEassign of pexpr * pexpr          (** assignment                         *)
  | PEcast   of pexpr * pcast          (** type cast                          *)
  | PEscope  of qualid * pexpr         (** expression under scope             *)
  | PEoutdef of ident * ident          (** out ident : ident (only in args)   *)
  | PEout    of ident                  (** empty string is normal outcome     *)
  | PEtup    of pexpr list             (** tuples                             *)
  | PEseq    of pexpr list             (** sequence                           *)
  | PEwhile  of pexpr * ploop          (** while loop                         *)
  | PEfor    of ident * pexpr * ploop  (** for-in loop                        *)
  | PEtry    of pexpr * poutdefs       (** try-with                           *)
  | PEforall of quant_vars * pexpr     (** universal quantifier               *)
  | PEexists of quant_vars * pexpr     (** existential quantifier             *)
  | PEassert of pexpr * pexpr          (** assertion                          *)
  | PEassume of pexpr * pexpr          (** hypothesis                         *)
  | PEfun    of pproto * pexpr         (** anonymous/incognito function       *)
  | PEany    of ppat * pexpr           (** condition introduction             *)
  | PEeps    of quant_vars * pexpr     (** condition Hilbert epsilon          *)
  | PEconj   of pexpr * pexpr          (** condition conjunction              *)
  | PEand    of pexpr * pexpr          (** conjunction                        *)
  | PEor     of pexpr * pexpr          (** disjunction                        *)
  | PEimply  of pexpr * pexpr          (** implication                        *)
  | PEequiv  of pexpr list             (** equivalence chain: e1 <->...<-> en *)
  | PEnot    of pexpr                  (** negation                           *)
  | PEtrue                             (** true                               *)
  | PEfalse                            (** false                              *)
  | PEhole                             (** specification fallthrough          *)

and ploop = ploop_spec list * pexpr    (** invariant + variant + body         *)

and quant_vars =
  { qq_vars   : ppat list;             (** bound variables                    *)
    qq_trigs  : pexpr list list; }     (** triggers                           *)

(** let/def/with introductions *)
and pintr =
  | PIpatexp of ppat * pexpr           (** pattern = expression               *)
  | PIoutdef of ident * ident          (** out ident [=|:] ident              *)
  | PIfundef of pproto * pexpr         (** prototype : body                   *)

(** outcome definition list *)
and poutdefs = (pout * pexpr) list

(** function prototype *)
and pproto =
  { pp_ident : ident option;           (** function name                      *)
    pp_params: parg list;              (** parameters                         *)
    pp_cast  : pcast;                  (** return type                        *)
    pp_spec  : pspec list; }           (** function contract                  *)

(** function parameters *)
and parg =
  | PAunsupported                      (* FIXME: remove constructor           *)
  | PApat  of ppat                     (** pattern                            *)
  | PAlist of ppat list * pty * ppat_spec list
  | PAinit of ppat * pexpr             (** initial argument                   *)
  | PAfun  of pproto                   (** HO parameter                       *)
  | PAlet  of pintr list               (** let-binding                        *)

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
  | PPscope of qualid * ppat           (** pattern under scope                *)
  | PPtup   of ppat list               (** tuple                              *)
  | PPor    of ppat list               (** alternatives                       *)
  | PPcast  of ppat * pty              (** type cast                          *)
  | PPapp   of qualid * ppat list      (** constructor                        *)
  | PPspec  of ppat * ppat_spec list   (** specification                      *)
  | PPghost of ppat                    (** ghost pattern                      *)
  | PPref   of ppat                    (** references                         *)

(** pattern specification *)
and ppat_spec =
  | PWwhen of pexpr                    (** when-clause                        *)
  | PWwith of pintr list               (** local outcome definition           *)

(** type casts *)
and pcast =
  | PCunsupported                      (* FIXME: remove constructor           *)
  | PCnone                             (** inferred                           *)
  | PCvoid                             (** no normal outcome                  *)
  | PCtype of pty                      (** types only                         *)
  | PCbind of (ppat * pty) list        (** identifiers and types              *)

(** function contracts *)
and pspec =
  | PSunsupported                      (* FIXME: remove constructor           *)
  | PSexpects of pexpr                 (** precondition                       *)
  | PSensures of pexpr                 (** postcondition                      *)
  | PSreturns of pexpr                 (** "result equals" postcondition      *)
  | PSreplies of poutdefs              (** general outcome postcondition      *)
  | PSvariant of pexpr                 (** recursive function variant         *)

(** loop specification *)
and ploop_spec =
  | PLinvariant of pexpr               (** invariant                          *)
  | PLvariant   of pexpr               (** variant                            *)

(** top-level declarations *)
type pdecl =
  | PDunsupported                      (* FIXME: remove constructor           *)
  | PDdef of pintr list                (** mutually recursive function defs   *)
  | PDabs of pproto                    (** function declaration               *)
  | PDval of ppat * pty                (** constant declaration               *)
  | PDmod of ident * pdecl list        (** module                             *)

(** source file *)
type pfile =
  pdecl list
