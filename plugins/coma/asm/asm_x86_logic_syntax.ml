open Why3

type bv = All | Half | Quarter | Lo | Hi

type reg_interp =
  | Rint
  | Ruint
  | Rbitv of bv

type reg = { reg_name: string;
             reg_type: reg_interp; }

type arith =
  | Acst of int
  | Areg of reg
  | Aneg of arith
  | Aadd of arith * arith
  | Asub of arith * arith
  | Amul of arith * arith
  | Adiv of arith * arith
  | Amod of arith * arith

type prop =
  | Pnot of prop
  | Pand of prop  * prop
  | Por  of prop  * prop
  | Peq  of arith * arith
  | Pne  of arith * arith
  | Plt  of arith * arith
  | Ple  of arith * arith
  | Pgt  of arith * arith
  | Pge  of arith * arith
