open Why3

type ident = string * Loc.position

type size = All | Half | Quarter | Lo | Hi

type reg_interp =
  | Rint  of size
  | Ruint
  | Rbitv of size

type reg = { reg_name: string;
             reg_type: reg_interp; }

type arith =
  | Acst of int
  | Avar of string
  | Areg of reg
  | Aapp of string * arith list
  | Aneg of arith
  | Aadd of arith * arith
  | Asub of arith * arith
  | Amul of arith * arith
  | Adiv of arith * arith
  | Amod of arith * arith
  | Alet of ident * arith * arith

type prop =
  | Ptrue
  | Pfalse
  | Pnot of prop
  | Pand of prop  * prop
  | Por  of prop  * prop
  | Paa  of prop  * prop
  | Pao  of prop  * prop
  | Pimp of prop  * prop
  | Piff of prop  * prop
  | Pcon of prop  * prop * prop option
  | Peq  of arith * arith
  | Pne  of arith * arith
  | Plt  of arith * arith
  | Ple  of arith * arith
  | Pgt  of arith * arith
  | Pge  of arith * arith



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
let qeq  = infix "="
let qne  = infix "<>"
let qlt  = infix "<"
let qgt  = infix ">"
let qle  = infix "<="
let qge  = infix ">="
let qadd = infix "+"
let qsub = infix "-"
let qmul = infix "*"
let qdiv = infix "/"
let qmod = infix "mod"

let qsi = qualid ["to_int"]
let qui = qualid ["to_uint"]


let reg r =
  let v = [tvar (qualid [r.reg_name])] in
  let bv = tapp (qualid ["to_bv64"])   in
  match r.reg_type with
  | Rint  _       -> tapp qsi v
  | Ruint         -> tapp qui v
  | Rbitv All     -> bv v
  | Rbitv Half    -> tapp (qualid ["C32";  "toSmall"]) [bv v]
  | Rbitv Quarter -> tapp (qualid ["C16";  "toSmall"]) [bv v]
  | Rbitv Lo      -> tapp (qualid ["C8";   "toSmall"]) [bv v]
  | Rbitv Hi      -> tapp (qualid ["C816"; "toSmall"]) [bv v]


let rec arith = function
  | Acst i        -> tconst i
  | Areg r        -> reg r
  | Aapp (f,  al) -> tapp (qualid [f]) (List.map arith al)
  | Avar v        -> tvar (qualid [v])
  | Aneg a        -> tapp qadd [arith a]
  | Aadd (a1, a2) -> tapp qadd [arith a1; arith a2]
  | Asub (a1, a2) -> tapp qsub [arith a1; arith a2]
  | Amul (a1, a2) -> tapp qmul [arith a1; arith a2]
  | Adiv (a1, a2) -> tapp qdiv [arith a1; arith a2]
  | Amod (a1, a2) -> tapp qmod [arith a1; arith a2]
  | Alet (i, a1, a2)-> assert false (* TODO *)

let rec term = function
  | Ptrue  -> ttrue
  | Pfalse -> tfalse
  | Pnot  p       -> tapp qnot [term  p]
  | Peq  (a1, a2) -> tapp qeq  [arith a1; arith a2]
  | Plt  (a1, a2) -> tapp qlt  [arith a1; arith a2]
  | Ple  (a1, a2) -> tapp qle  [arith a1; arith a2]
  | Pgt  (a1, a2) -> tapp qgt  [arith a1; arith a2]
  | Pge  (a1, a2) -> tapp qge  [arith a1; arith a2]
  | Pand (p1, p2) ->
      pterm (Tbinop (term p1, Dterm.DTand, term p2))
  | Por  (p1, p2) ->
      pterm (Tbinop (term p1, Dterm.DTor, term p2))
  | Paa  (p1, p2) ->
      pterm (Tbinop (term p1, Dterm.DTand_asym, term p2))
  | Pao  (p1, p2) ->
      pterm (Tbinop (term p1, Dterm.DTor_asym, term p2))
  | Pimp (p1, p2) ->
      pterm (Tbinop (term p1, Dterm.DTimplies, term p2))
  | Pcon (p1, p2, None) ->
      pterm (Tif (term p1, term p2, ttrue))
  | Pcon (p1, p2, Some p3) ->
      pterm (Tif (term p1, term p2, term p3))
  | Pne  (a1, a2) ->
      pterm (Tnot (tapp qeq [arith a1; arith a2]))
  | Piff (p1, p2) ->
      pterm (Tbinop (term p1, Dterm.DTiff, term p2))