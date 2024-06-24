%{
open Asm_x86_logic_syntax

let () = Exn_printer.register (fun fmt exn -> match exn with
  | Error -> Format.pp_print_string fmt "syntax error"
  | _ -> raise exn)

let floc s e = Loc.extract (s,e)
let mk_term_lo d s e = { term_desc = d; term_loc = floc s e }
let mk_id id s e = Ptree.{ id_str = id; id_ats = []; id_loc = floc s e }
%}

%token LEFTPAR RIGHTPAR
%token EQ NE LT GT LE GE
%token NOT AND AAND OR AOR
%token DOT LBRACK RBRACK
%token MEM
%token IFF IMP
%token LET IN AT
%token IF THEN ELSE EXISTS FORALL
%token TRUE FALSE
%token ADD SUB MUL DIV MOD NEG
%token U
%token EOF

%token <int>    INT SIZE
%token <string> IDENT LABEL

%token <Asm_x86_logic_syntax.reg>  REG
%token <Asm_x86_logic_syntax.size> BV

%start main maintl reglist
%type <Asm_x86_logic_syntax.entry> maintl
%type <Asm_x86_logic_syntax.term>  main
%type <Asm_x86_logic_syntax.reg list> reglist

%right IN
%nonassoc prec_no_else
%nonassoc DOT ELSE
%right    IFF IMP
%right    OR AOR
%right    AND AAND
%nonassoc NOT
%right    EQ NE LE LT GE GT
%nonassoc AT
%left     ADD SUB
%left     MUL DIV MOD
%nonassoc unary_minus

%%

main:
| term  EOF       { $1 }
;

maintl:
| term  EOF       { Term  $1 }
| label EOF       { Label $1 }
;

reglist:
| REG* EOF        { $1 }
;

label:
| LABEL { $1 }
;

term:
| term_desc       { mk_term_lo $1 $startpos $endpos }
;

term_desc:
| TRUE            { Ttrue         }
| FALSE           { Tfalse        }
| expr            { $1            }
| NOT term        { Tnot  $2      }
| term AAND term  { Taa  ($1, $3) }
| term AND  term  { Tand ($1, $3) }
| term AOR  term  { Tao  ($1, $3) }
| term IFF  term  { Tiff ($1, $3) }
| term IMP  term  { Timp ($1, $3) }
| term OR   term  { Tor  ($1, $3) }
| term EQ   term  { Teq  ($1, $3) }
| term GE   term  { Tge  ($1, $3) }
| term GT   term  { Tgt  ($1, $3) }
| term LE   term  { Tle  ($1, $3) }
| term LT   term  { Tlt  ($1, $3) }
| term NE   term  { Tne  ($1, $3) }
| term ADD  term  { Tadd ($1, $3) }
| term SUB  term  { Tsub ($1, $3) }
| term MUL  term  { Tmul ($1, $3) }
| term DIV  term  { Tdiv ($1, $3) }
| term MOD  term  { Tmod ($1, $3) }
| NEG term %prec unary_minus           { Tneg $2 }
| IF term THEN term %prec prec_no_else { Tif($2, $4, None) }
| IF term THEN term ELSE term          { Tif($2, $4, Some $6) }
| LET ident EQ term IN term            { Tlet ($2, $4, $6) }
| quant ident+ DOT term                { Tqua ($1, $2, $4) }
| term AT ident                        { Tat  ($1, $3) }
;

expr:
| arith                       { $1 }
| IDENT arith+                { Tapp ($1, List.map (fun e -> mk_term_lo e $startpos $endpos) $2) }
;

arith:
| LEFTPAR term_desc RIGHTPAR  { $2      }
| INT                         { Tcst $1 }
| IDENT                       { Tvar $1 }
| reg                         { Treg $1 }
| MEM LBRACK term RBRACK SIZE { Tmea ($3, $5) }
;

reg:
| REG    {   $1                            }
| REG BV { { $1 with reg_type = Rbitv $2 } }
| REG U  { { $1 with reg_type = Ruint    } }
;


%inline quant:
| EXISTS { Dterm.DTexists }
| FORALL { Dterm.DTforall }
;

ident:
| IDENT  { mk_id $1 $startpos $endpos }
;
