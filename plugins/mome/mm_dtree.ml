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
open Mm_ttree

(** destructive type variables *)
type dtvar =
  | DVequ of dtexp                     (** equal to [dtexp]                   *)
  | DVvar of tvar                      (** unassigned variable                *)

(** type expressions *)
and dtexp =
  | DTvar of dtvar ref                 (** destructive variable               *)
  | DTutv of tvar                      (** user type variable                 *)
  | DTapp of tsym * dtexp list         (** type application                   *)

(** outcome symbols *)
type dosym =
  { dos_name : ident;                  (** outcome name                       *)
    dos_type : dtexp; }                (** outcome payload type               *)

module Dos = MakeMSHW(struct
  type t = dosym
  let tag d = d.dos_name.id_tag
end)

module Mdos = Dos.M

(** full type per outcome *)
type dtype =
  dtexp Mdos.t

(** variable symbols *)
type dvsym =
  { dvs_name : ident;                  (** variable name                      *)
    dvs_type : dtexp; }                (** variable type                      *)

(** function symbols *)
type dfsym =
  { dfs_name : ident;                  (** function name                      *)
    dfs_args : dvsym list;             (** arguments                          *)
    dfs_init : (dvsym * dexpr) list;   (** initial values                     *)
    dfs_type : dtype; }                (** result type                        *)

(** patterns *)
and dpatt =
  | DPvar of dvsym                     (** variable                           *)
  | DPapp of dfsym * dpatt list        (** constructor application            *)
  | DPout of dosym * dpatt list        (** outcome handler                    *)
  | DPalt of dpatt list                (** alternatives                       *)

(** expressions *)
and dexpr =
  { de_desc : dedsc;                   (** expression kind                    *)
    de_type : dtype; }                 (** expression type                    *)

(** expression kinds *)
and dedsc =
  | DEvar of dvsym                     (** variable                           *)
  | DEcst of Constant.constant         (** constant                           *)
  | DEapp of dfsym * dexpr list        (** function application               *)
  | DEcnd of dexpr * dexpr * dexpr     (** if-then-else                       *)
  | DEmat of dexpr * dintr list        (** filtering                          *)
  | DElet of dintr list * dexpr        (** local definition                   *)
  | DEset of dpatt * dexpr             (** assignment                         *)
  | DEght of dexpr                     (** ghost                              *)
  | DEout of dosym * dexpr list        (** outcome raise                      *)
and dintr = dpatt * dexpr

(* utilities *)
let rec pp_dtexp fmt : dtexp -> unit = let open Format in function
  | DTutv v
  | DTvar { contents = DVvar v } -> fprintf fmt "%a" pp_tvar v
  | DTvar { contents = DVequ d } -> fprintf fmt "%a" pp_dtexp d
  | DTapp (t, l) -> fprintf fmt "%a%a" pp_tsym t pp_tapp_args l
and pp_tapp_args fmt : dtexp list -> unit = let open Format in
  let pp_l = pp_print_list ~pp_sep:(fun fmt () -> fprintf fmt ", ") pp_dtexp in
  function [] -> () | l -> fprintf fmt " (%a)" pp_l l

(* constructors, built-in values *)

(** fresh destructive type variable *)
let mk_dtexp_fresh () : dtexp =
  DTvar (ref @@ DVvar (mk_tvar @@ id_fresh "mu"))

(** rigid conversion (no unification possible) *)
let rec dtexp_of_texp : texp -> dtexp = function
  | Tvar v      -> DTutv v
  | Tapp (s, l) -> DTapp (s, List.map dtexp_of_texp l)

let dte_unit   : dtexp = DTapp (ts_unit,   [])
let dte_int    : dtexp = DTapp (ts_int,    [])
let dte_bool   : dtexp = DTapp (ts_bool,   [])
let dte_float  : dtexp = DTapp (ts_float,  [])
let dte_string : dtexp = DTapp (ts_string, [])

let dte_tuple (l : dtexp list) : dtexp = DTapp (ts_tuple @@ List.length l, l)
let dte_arrow (l : dtexp) (r : dtexp) : dtexp = DTapp (ts_arrow, [l; r])

let mk_dtype : (dosym * dtexp) list -> dtype = Mdos.of_list

let dosym_of_osym (s : osym) : dosym =
  { dos_name = s.os_name; dos_type = dtexp_of_texp s.os_type }

let dos_normal : dosym = dosym_of_osym os_normal

let dtype_of_otyp (t : ty) : dtype =
  let f (o, e) = dosym_of_osym o, dtexp_of_texp e in
  mk_dtype @@ List.map f @@ Mos.bindings t

let mk_normal_dtype (e : dtexp) : dtype =
  mk_dtype [dos_normal, e]

let dty_unit_normal   : dtype = mk_normal_dtype dte_unit
let dty_int_normal    : dtype = mk_normal_dtype dte_int
let dty_bool_normal   : dtype = mk_normal_dtype dte_bool
let dty_float_normal  : dtype = mk_normal_dtype dte_float
let dty_string_normal : dtype = mk_normal_dtype dte_string

let mk_dexpr (d : dedsc) (t : dtype) : dexpr =
  { de_desc = d; de_type = t }

(* getters *)

let get_outcome_type (o : dosym) (e : dexpr) : dtexp = Mdos.find o e.de_type
let get_normal_type : dexpr -> dtexp = get_outcome_type dos_normal

let get_named_types (e : dexpr) : dtype = Mdos.remove dos_normal e.de_type

(* unification *)
let uerror s = Loc.errorm @@ "[mome typing] unification error: " ^^ s

let rec occur_check (v : tvar) : dtexp -> bool = function
  | DTvar { contents = DVvar u } | DTutv u -> tvar_equal u v
  | DTvar { contents = DVequ t }           -> occur_check v t
  | DTapp (_, l)                           -> List.exists (occur_check v) l

let rec unify_dtexp (l : dtexp) (r : dtexp) : dtexp =
  match l, r with
  | DTvar { contents = DVequ l' }, r' | l', DTvar { contents = DVequ r' } ->
      unify_dtexp l' r'
  | DTvar { contents = DVvar vl }, DTvar { contents = DVvar vr }
  | DTutv vl, DTutv vr when tvar_equal vl vr -> l
  | (DTvar ({ contents = DVvar v } as r) as t), d
  | d, (DTvar ({ contents = DVvar v } as r) as t) ->
      if occur_check v d then uerror "%a occurs inside %a" pp_tvar v pp_dtexp d;
      r := DVequ d; t
  | DTapp (tl, al), DTapp (tr, ar) when tsym_equal tl tr ->
      DTapp (tl, List.map2 unify_dtexp al ar)
  | DTutv _, _ | _, DTutv _ | DTapp _, DTapp _ -> raise Exit

let unify_dtype : dtype -> dtype -> dtype =
  Mdos.union (fun s l r -> Some (unify_dtexp s.dos_type @@ unify_dtexp l r))

(* inference *)
let dexpr (d : dedsc) : dexpr =
  mk_dexpr d @@ match d with
  | DEvar v -> mk_normal_dtype v.dvs_type
  | DEcst c -> dtype_of_otyp @@ ty_of_constant c
  | DEapp (f, a) ->
      let res = mk_dtexp_fresh () in
      let apply_arg (o, r) a =
        unify_dtype o @@ get_named_types a, dte_arrow (get_normal_type a) r in
      let (out, app) = List.fold_left apply_arg (Mdos.empty, res) a in
      unify_dtype f.dfs_type (mk_normal_dtype app)
  | DEcnd (c, t, f) ->
      let o = Mdos.remove dos_normal @@ unify_dtype c.de_type dty_bool_normal in
      unify_dtype t.de_type @@ unify_dtype f.de_type o
  | DEmat (e, l) ->
      assert false
  | DElet (l, e) ->
      assert false
  | DEset (p, e) -> dtype_of_otyp ty_unit_normal
  | DEght e      -> e.de_type (* TODO: ghost information? *)
  | DEout (o, a) ->
      (* get the normal outcomes of the arguments *)
      let dta = List.map get_normal_type a in
      (* build the raised outcome type, checking against the argument types *)
      let dty = mk_dtype [o, unify_dtexp o.dos_type @@ dte_tuple dta] in
      (* unify with named outcome types of the arguments *)
      let da = List.map get_named_types a in
      Mdos.remove dos_normal @@ List.fold_left unify_dtype dty da
