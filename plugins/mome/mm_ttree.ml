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
    os_type : texp; }                  (** outcome payload type               *)

module Osym = MakeMSHW(struct
  type t = osym
  let tag o = o.os_name.id_tag
end)

module Mos = Osym.M

(** full types per outcome *)
type ty =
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
    fs_type : ty; }                    (** full type per outcome              *)

(** patterns *)
and patt =
  | Pvar of vsym                       (** variable                           *)
  | Papp of fsym * patt list           (** constructor application            *)
  | Pout of osym * patt list           (** outcome matching                   *)
  | Palt of patt list                  (** alternatives                       *)

(** expressions *)
and expr =
  { e_desc : edsc;
    e_type : ty; }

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

(* utilities *)

(* pretty-printing *)
let pp_tvar fmt (v : tvar) : unit =
  Format.fprintf fmt "'%s" v.tv_name.id_string

let pp_tsym fmt (s : tsym) : unit =
  Format.fprintf fmt "%s" s.ts_name.id_string

(* equality *)
let tvar_equal : tvar -> tvar -> bool = (==)
let tsym_equal : tsym -> tsym -> bool = (==)

(* constructors *)
let mk_tvar (n : preid) : tvar =
  { tv_name = id_register n }

let mk_tsym (i : preid) (a : tvar list) ?(e : texp option) () : tsym =
  { ts_name = id_register i; ts_args = a; ts_expr = e }

let mk_tapp (t : tsym) (a : texp list) : texp =
  let lt = List.length t.ts_args and la = List.length a in
  if lt = la then Tapp (t, a)
  else Loc.errorm "%s expects %d arguments; got %d" t.ts_name.id_string lt la

let mk_osym (o : preid) (t : texp) : osym =
  { os_name = id_register o; os_type = t }

(* built-in symbols *)

(* types *)
let ts_int    : tsym = mk_tsym (id_fresh "int")    [] ()
let ts_bool   : tsym = mk_tsym (id_fresh "bool")   [] ()
let ts_unit   : tsym = mk_tsym (id_fresh "unit")   [] ()
let ts_float  : tsym = mk_tsym (id_fresh "float")  [] ()
let ts_string : tsym = mk_tsym (id_fresh "string") [] ()

let ts_tuple : int -> tsym = Hint.memo 17 @@ fun n ->
  let a = List.init n @@ fun _ -> mk_tvar @@ id_fresh "a" in
  mk_tsym (id_fresh @@ "tuple" ^ string_of_int n) a ()

let ts_arrow : tsym =
  let a = [mk_tvar @@ id_fresh "a"; mk_tvar @@ id_fresh "b"] in
  mk_tsym (id_fresh @@ op_infix "->") a ()

let te_int    : texp = mk_tapp ts_int    []
let te_bool   : texp = mk_tapp ts_bool   []
let te_unit   : texp = mk_tapp ts_unit   []
let te_float  : texp = mk_tapp ts_float  []
let te_string : texp = mk_tapp ts_string []

let te_tuple (a : texp list) : texp =
  mk_tapp (ts_tuple @@ List.length a) a

let te_arrow (ta : texp) (tb : texp) : texp =
  mk_tapp ts_arrow [ta; tb]

(* outcomes *)
let os_normal : osym =
  mk_osym (id_fresh "") @@ Tvar (mk_tvar @@ id_fresh "a")

(* full types *)
let mk_ty_normal (t : texp) : ty = Mos.of_list [os_normal, t]

let ty_int_normal    : ty = mk_ty_normal te_int
let ty_bool_normal   : ty = mk_ty_normal te_bool
let ty_unit_normal   : ty = mk_ty_normal te_unit
let ty_float_normal  : ty = mk_ty_normal te_float
let ty_string_normal : ty = mk_ty_normal te_string

let ty_tuple_normal (a : texp list) : ty = mk_ty_normal @@ te_tuple a

let ty_arrow_normal (l : texp) (r : texp) : ty = mk_ty_normal @@ te_arrow l r

let ty_of_constant : Constant.constant -> ty = function
  | Constant.ConstInt _  -> ty_int_normal
  | Constant.ConstReal _ -> ty_float_normal
  | Constant.ConstStr _  -> ty_string_normal
