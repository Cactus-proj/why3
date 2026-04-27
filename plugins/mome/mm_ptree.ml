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
type ptexp =
  | PTvar of ident                     (** type variable                      *)
  | PTapp of qualid * ptexp list       (** type constuctor                    *)
  | PTtup of ptexp list                (** n-tuple                            *)
  | PTmap of ptexp * ptexp             (** mapping (arrow)                    *)
  | PTptr of ptexp                     (** pointer type                       *)
  | PTscp of qualid option * ptexp     (** type under scope                   *)

(** record field definitions *)
type ptfield =
  { pf_name: ident;                    (** field name                         *)
    pf_ghst: bool;                     (** ghost status                       *)
    pf_muta: bool;                     (** mutable status                     *)
    pf_type: ptexp; }                  (** field type                         *)

(** ADT constructor payloads *)
type ptbody =
  | PBrec of ptfield list              (** record                             *)
  | PBarg of ptexp list                (** simple types                       *)

(** type definition body *)
type ptdef =
  | PTadt of (ident * ptbody) list     (** algebraic data type                *)
  | PTexp of ptexp                     (** type alias                         *)

(** logical variables *)
type quant_var =
  { qv_ident: ident;                   (** name with location and attributes  *)
    qv_cast:  ptexp option; }          (** type, if given                     *)

(** type definition *)
type ptype =
  { pt_name : ident;                   (** type name                          *)
    pt_args : ident list;              (** type arguments                     *)
    pt_defn : ptdef option;            (** type definition                    *)
    pt_invt : pexpr list; }            (** type invariants                    *)

(** expressions *)
and pexpr =
  { pe_desc : pexpr_desc;              (** expression kind                    *)
    pe_loc  : loc;                     (** location in source file            *)
    pe_ats  : attr list; }             (** attributes                         *)

(** expression kinds *)
and pexpr_desc =
  | PEconst  of Constant.constant      (** constants                          *)
  | PEident  of qualid                 (** (qualified) identifiers            *)
  | PEif     of pexpr * pexpr * pexpr  (** if-then-else                       *)
  | PEapp    of pexpr * pexpr          (** application                        *)
  | PEchain  of pexpr list             (** relation chain: e1 o1 e2 o2 ... en *)
  | PEfield  of qualid                 (** field accessor                     *)
  | PEtupfld of int                    (** tuple field accessor               *)
  | PEwhere  of pexpr * pintr list     (** where-definition                   *)
  | PEletin  of pintr list * pexpr     (** local definition                   *)
  | PErecord of pexpr * pfields        (** record construction or update      *)
  | PErange  of range                  (** from, range, to                    *)
  | PEaccess of pexpr * pexpr * pexpr list  (** container,accessor,index list *)
  | PEassign of pexpr * pexpr          (** assignment                         *)
  | PEcast   of pexpr * ptexp          (** type cast                          *)
  | PEoutdef of ident * ident          (** out ident : ident (only in args)   *)
  | PEout    of ident                  (** empty string is normal outcome     *)
  | PEptr    of pexpr                  (** pointer to an l-value              *)
  | PEtup    of pexpr list             (** tuples                             *)
  | PEseq    of pexpr list             (** sequence                           *)
  | PEwhile  of pexpr * ploop          (** while loop                         *)
  | PEfor    of ident * pexpr * ploop  (** for-in loop                        *)
  | PEask    of pexpr * poutdefs       (** ask-with                           *)
  | PEforall of quant_prefix * pexpr   (** universal quantifier               *)
  | PEexists of quant_prefix * pexpr   (** existential quantifier             *)
  | PEassert of pexpr * pexpr          (** assertion                          *)
  | PEassume of pexpr * pexpr          (** hypothesis                         *)
  | PEghost  of pexpr                  (** ghost expression                   *)
  | PEfun    of psig * pexpr           (** anonymous/incognito function       *)
  | PEany    of ppatt * pexpr          (** condition introduction             *)
  | PEeps    of quant_prefix * pexpr   (** condition Hilbert epsilon          *)
  | PEconj   of pexpr * pexpr          (** condition conjunction              *)
  | PEand    of pexpr * pexpr          (** conjunction                        *)
  | PEor     of pexpr * pexpr          (** disjunction                        *)
  | PEimply  of pexpr * pexpr          (** implication                        *)
  | PEequiv  of pexpr list             (** equivalence chain: e1 <->...<-> en *)
  | PEnot    of pexpr                  (** negation                           *)
  | PEtrue                             (** true                               *)
  | PEfalse                            (** false                              *)
  | PEhole                             (** specification fallthrough          *)
  | PEscope  of qualid option * pexpr_desc  (** expression under scope        *)

(** ranges *)
and range =
  { rg_lexp: pexpr option;             (** LHS expression                     *)
    rg_linc: bool;                     (** LHS included (if false, excluded)  *)
    rg_rise: bool;                     (** step is +1   (if false, -1)        *)
    rg_rinc: bool;                     (** RHS included (if false, excluded)  *)
    rg_rexp: pexpr option; }           (** RHS expression                     *)

(** record fields *)
and pfields = (qualid * pexpr) list

(** loop bodies *)
and ploop = ploop_spec list * pexpr    (** invariant + variant + body         *)

(** quantified variables *)
and quant_prefix =
  { qp_vars   : quant_var list;        (** bound variables                    *)
    qp_trigs  : pexpr list list; }     (** triggers                           *)

(** outcome definition list *)
and poutdefs = (pout list * pexpr) list

(** outcomes *)
and pout =
  | POpat   of ppatt                   (** normal outcome                     *)
  | POnamed of ident * parg list       (** named outcome                      *)

(** let/def/with introductions *)
and pintr =
  | PIpatexp of ppatt * pexpr          (** pattern = expression               *)
  | PIoutdef of ident * ident          (** out ident [=|:] ident              *)
  | PIfundef of psig * pexpr           (** prototype : body                   *)

(** function signature *)
and psig =
  { ps_name   : ident option;          (** function name                      *)
    ps_lval   : bool;                  (** true if produces an l-value        *)
    ps_ghost  : bool;                  (** true if ghost function             *)
    ps_params : parg list;             (** parameters                         *)
    ps_cast   : pout list option;      (** outcome description                *)
    ps_spec   : pspec list; }          (** function contract                  *)

(** function parameter under scope *)
and parg = qualid option * parg_desc

(** function parameter *)
and parg_desc =
  | PApat  of ppatt                    (** pattern                            *)
  | PAspec of ppat_spec                (** "with"/"when"                      *)
  | PAinit of ppatt * pexpr            (** initial argument                   *)
  | PAfun  of psig                     (** HO parameter                       *)
  | PAlet  of pintr list               (** let-binding                        *)

(** patterns *)
and ppatt =
  { pp_desc : ppat_desc;               (** pattern kind                       *)
    pp_loc  : loc; }                   (** location in source file            *)

(** pattern kinds *)
and ppat_desc =
  | PPwild                             (** wildcard                           *)
  | PPident of ident                   (** variable                           *)
  | PPtup   of ppatt list              (** tuple                              *)
  | PPor    of ppatt list              (** alternatives                       *)
  | PPcast  of ppatt * ptexp           (** type cast                          *)
  | PPas    of ppatt * ppatt           (** "as" pattern                       *)
  | PPapp   of qualid * ppatt list     (** constructor                        *)
  | PPspec  of ppatt * ppat_spec       (** specification                      *)
  | PPghost of ppatt                   (** ghost pattern                      *)
  | PPptr   of ppatt                   (** pointer pattern                    *)
  | PPfield of ppatt * (qualid * ppatt) list    (** record pattern            *)
  | PPscope of qualid option * ppat_desc  (** pattern under scope             *)

(** pattern specification *)
and ppat_spec =
  | PWwhen of pexpr                    (** when-clause                        *)
  | PWwith of pintr list               (** local outcome definition           *)

(** function contracts *)
and pspec =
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
  | PDdef of pintr list                (** mutually recursive function defs   *)
  | PDabs of psig                      (** function declaration               *)
  | PDval of ppatt                     (** constant declaration               *)
  | PDmod of ident * pdecl list        (** module definition                  *)
  | PDuse of qualid * ident option     (** module use                         *)
  | PDtyp of ptype list                (** type definitions                   *)

(** source file *)
type pfile =
  pdecl list
