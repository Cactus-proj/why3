open Why3

type size = All | Half | Quarter | Lo | Hi

type reg_interp =
  | Rint  of size
  | Ruint
  | Rbitv of size

type reg = {
  reg_name: string;
  reg_type: reg_interp;
}

type term = {
  term_desc: term_desc;
  term_loc: Loc.position;
}

and term_desc =
  | Tcst of int
  | Treg of reg
  | Tvar of string
  | Tmea of term * int
  | Tapp of string * term list
  | Tneg of term
  | Tadd of term * term
  | Tsub of term * term
  | Tmul of term * term
  | Tdiv of term * term
  | Tmod of term * term

  | Tlet of Ptree.ident * term * term
  | Tqua of Dterm.dquant * Ptree.ident list * term
  | Tat  of term * Ptree.ident

  | Ttrue
  | Tfalse
  | Tnot of term
  | Tand of term * term
  | Tor  of term * term
  | Taa  of term * term
  | Tao  of term * term
  | Timp of term * term
  | Tiff of term * term
  | Tif  of term * term * term option

  | Teq  of term * term
  | Tne  of term * term
  | Tlt  of term * term
  | Tle  of term * term
  | Tgt  of term * term
  | Tge  of term * term

  (* | Tlet of ident * term * term *)

type label = string

type entry =
  | Label of label
  | Term  of term

open Ptree_helpers

let pterm  = Ptree_helpers.term
let ttrue  = pterm Ptree.Ttrue
let tfalse = pterm Ptree.Tfalse

let infix s = Ptree.Qident (ident (Ident.op_infix s))
let qnot = infix "not"
let qand = infix "/\\"
let qor  = infix "\\/"
let qimp = infix "->"
let qequ = infix "<->"
let qaa  = infix "&&"
let qao  = infix "||"
let qadd = infix "+"
let qsub = infix "-"
let qmul = infix "*"
let qdiv = infix "/"
let qmod = infix "mod"

let qeq  = ident (Ident.op_infix "=")
let qne  = ident (Ident.op_infix "<>")
let qlt  = ident (Ident.op_infix "<")
let qgt  = ident (Ident.op_infix ">")
let qle  = ident (Ident.op_infix "<=")
let qge  = ident (Ident.op_infix ">=")

let qsi = qualid ["to_int"]
let qui = qualid ["to_uint"]

let reg ?(loc=Loc.dummy_position) r =
  let v = [tvar ~loc (qualid [r.reg_name])] in
  let bv = tapp ~loc (qualid ["to_bv64"])   in
  let bv_size size = tapp ~loc (qualid [size;  "toSmall"]) [bv v] in
  match r.reg_type with
  | Rint  All     -> tapp ~loc qsi v
  | Rint  Half    -> tapp ~loc qsi [bv_size "C32" ]
  | Rint  Quarter -> tapp ~loc qsi [bv_size "C16" ]
  | Rint  Lo      -> tapp ~loc qsi [bv_size "C8"  ]
  | Rint  Hi      -> tapp ~loc qsi [bv_size "C816"]
  | Ruint         -> tapp ~loc qui v
  | Rbitv All     -> bv v
  | Rbitv Half    -> bv_size "C32"
  | Rbitv Quarter -> bv_size "C16"
  | Rbitv Lo      -> bv_size "C8"
  | Rbitv Hi      -> bv_size "C816"

let rec term t =
  let loc = t.term_loc in
  match t.term_desc with
  | Treg  r          -> reg ~loc r
  | Tcst  i          -> tconst ~loc i
  | Ttrue            -> pterm ~loc  Ptree.Ttrue
  | Tfalse           -> pterm ~loc  Ptree.Tfalse
  | Tapp (f,  al)    -> tapp  ~loc (qualid [f]) (List.map term al)
  | Tvar  v          -> tvar  ~loc (qualid [v])
  | Tneg  a          -> tapp  ~loc  qadd   [term a]
  | Tadd (t1, t2)    -> tapp  ~loc  qadd   [term t1; term t2]
  | Tsub (t1, t2)    -> tapp  ~loc  qsub   [term t1; term t2]
  | Tmul (t1, t2)    -> tapp  ~loc  qmul   [term t1; term t2]
  | Tdiv (t1, t2)    -> tapp  ~loc  qdiv   [term t1; term t2]
  | Tmod (t1, t2)    -> tapp  ~loc  qmod   [term t1; term t2]
  | Tnot  t          -> tapp  ~loc  qnot   [term  t]
  | Teq  (t1, t2)    -> pterm ~loc (Tinfix (term t1, qeq, term t2))
  | Tat  (t, i)      -> pterm ~loc (Tat    (term t, i))
  | Tlt  (t1, t2)    -> pterm ~loc (Tinfix (term t1, qlt, term t2))
  | Tle  (t1, t2)    -> pterm ~loc (Tinfix (term t1, qle, term t2))
  | Tgt  (t1, t2)    -> pterm ~loc (Tinfix (term t1, qgt, term t2))
  | Tge  (t1, t2)    -> pterm ~loc (Tinfix (term t1, qge, term t2))
  | Tand (t1, t2)    -> pterm ~loc (Tbinop (term t1, Dterm.DTand,      term t2))
  | Tor  (t1, t2)    -> pterm ~loc (Tbinop (term t1, Dterm.DTor,       term t2))
  | Taa  (t1, t2)    -> pterm ~loc (Tbinop (term t1, Dterm.DTand_asym, term t2))
  | Tao  (t1, t2)    -> pterm ~loc (Tbinop (term t1, Dterm.DTor_asym,  term t2))
  | Timp (t1, t2)    -> pterm ~loc (Tbinop (term t1, Dterm.DTimplies,  term t2))
  | Tiff (t1, t2)    -> pterm ~loc (Tbinop (term t1, Dterm.DTiff,      term t2))
  | Tne  (t1, t2)    -> pterm ~loc (Tnot   (tapp (Qident qeq) [term t1; term t2]))
  | Tlet (i, t1, t2) -> pterm ~loc (Tlet   (i, term t1, term t2))
  | Tqua (q, il, t)  ->
      let bl = List.map Ptree.(fun i -> i.id_loc, Some i, false, None) il in
      pterm ~loc (Tquant (q, bl, [], term t))
  | Tif  (t1, t2, None)    -> pterm ~loc (Tif (term t1, term t2, ttrue))
  | Tif  (t1, t2, Some p3) -> pterm ~loc (Tif (term t1, term t2, term p3))
  |_ -> assert false
