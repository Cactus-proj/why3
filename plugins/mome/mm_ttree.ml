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

(** type variables *)
type tvar =
  { tv_name : ident; }

(** type symbols *)
type tsym =
  { ts_name : ident;                   (** name                               *)
    ts_args : tvar list;               (** type parameters                    *)
    ts_expr : texp option; }           (** optional definition                *)

(** type expressions *)
and texp =
  | Tvar of tvar                       (** type variable                      *)
  | Tapp of tsym * texp list           (** type application                   *)

(** outcome symbols *)
type osym =
  { os_name : ident;                   (** outcome name                       *)
    os_args : texp list; }             (** outcome parameters                 *)

module Osym = MakeMSHW(struct
  type t = osym
  let tag o = o.os_name.id_tag
end)

module Mos = Osym.M

(** full types per outcome *)
type otyp =
  texp Mos.t

(** program variables *)
type vsym =
  { vs_name : ident;                   (** name                               *)
    vs_type : texp; }                  (** type                               *)

(** function symbols *)
type fsym =
  { fs_name : ident;                   (** name                               *)
    fs_args : vsym list;               (** argument list                      *)
    fs_init : (vsym * expr) list;      (** initial values                     *)
    fs_type : otyp; }                  (** full type per outcome              *)

(** patterns *)
and patt =
  | Pvar of vsym                       (** variable                           *)
  | Papp of fsym * patt list           (** constructor application            *)
  | Pout of osym * patt list           (** outcome matching                   *)
  | Palt of patt list                  (** alternatives                       *)

(** expressions *)
and expr =
  { e_desc : edsc;
    e_type : otyp; }

(** expression kinds *)
and edsc =
  | Evar of vsym                       (** variables                          *)
  | Ecst of Constant.constant          (** constants                          *)
  | Eapp of fsym * expr list           (** function application               *)
  | Ecnd of expr * expr * expr         (** if-then-else                       *)
  | Emat of expr * (patt * expr) list  (** pattern-matching                   *)
  | Elet of patt * expr * expr         (** local definitions                  *)
  | Eset of patt * expr                (** assignments                        *)
  | Eght of expr                       (** ghost expressions                  *)
  | Eout of osym * expr list           (** outcome raise                      *)

(* constructors *)

let mk_tvar (n : preid) : tvar =
  { tv_name = id_register n }

let mk_tsym (i : preid) (a : tvar list) ?(e : texp option) () : tsym =
  { ts_name = id_register i; ts_args = a; ts_expr = e }

let mk_tapp (t : tsym) (a : texp list) : texp =
  let lt = List.length t.ts_args and la = List.length a in
  if lt = la then Tapp (t, a)
  else Loc.errorm "%s expects %d arguments; got %d" t.ts_name.id_string lt la

let mk_osym (o : preid) (a : texp list) : osym =
  { os_name = id_register o; os_args = a }

(* built-in symbols *)

(* types *)
let ts_int    : tsym = mk_tsym (id_fresh "int")    [] ()
let ts_bool   : tsym = mk_tsym (id_fresh "bool")   [] ()
let ts_float  : tsym = mk_tsym (id_fresh "float")  [] ()
let ts_string : tsym = mk_tsym (id_fresh "string") [] ()

let ts_tuple : int -> tsym = Hint.memo 17 @@ fun n ->
  let a = List.init n @@ fun _ -> mk_tvar @@ id_fresh "a" in
  mk_tsym (id_fresh @@ "tuple" ^ string_of_int n) a ()

let ts_arrow : tsym =
  let a = [mk_tvar @@ id_fresh "a"; mk_tvar @@ id_fresh "b"] in
  mk_tsym (id_fresh @@ op_infix "->") a ()

let ty_int    : texp = mk_tapp ts_int    []
let ty_bool   : texp = mk_tapp ts_bool   []
let ty_float  : texp = mk_tapp ts_float  []
let ty_string : texp = mk_tapp ts_string []

let ty_tuple (a : texp list) : texp =
  mk_tapp (ts_tuple @@ List.length a) a

let ty_arrow (ta : texp) (tb : texp) : texp =
  mk_tapp ts_arrow [ta; tb]

(* outcomes *)
let os_normal : osym =
  mk_osym (id_fresh "") [Tvar (mk_tvar @@ id_fresh "a")]
