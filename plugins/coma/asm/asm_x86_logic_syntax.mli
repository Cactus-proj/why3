type size = All | Half | Quarter | Lo | Hi
type reg_interp = Rint of size | Ruint | Rbitv of size
type reg = { reg_name : string; reg_type : reg_interp }

type term = {
  term_desc : term_desc;
  term_loc : Why3.Loc.position;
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
  | Tlet of Why3.Ptree.ident * term * term
  | Tqua of Why3.Dterm.dquant * Why3.Ptree.ident list * term
  | Tat of term * Why3.Ptree.ident
  | Ttrue
  | Tfalse
  | Tnot of term
  | Tand of term * term
  | Tor of term * term
  | Taa of term * term
  | Tao of term * term
  | Timp of term * term
  | Tiff of term * term
  | Tif of term * term * term
  | Teq of term * term
  | Tne of term * term
  | Tlt of term * term
  | Tle of term * term
  | Tgt of term * term
  | Tge of term * term

val term : term -> Why3.Ptree.term

