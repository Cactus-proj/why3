%{
(* open Why3 *)
open Asm_x86_logic_syntax
%}

%token LEFTPAR RIGHTPAR
%token EQ NE LT GT LE GE
%token NOT OR AND AOR AAND 
%token IF THEN ELSE IN LET
%token TRUE FALSE
%token IFF IMP
%token ADD SUB MUL DIV MOD NEG
%token U
%token EOF

%token <int>    INT
%token <string> IDENT

%token <Asm_x86_logic_syntax.reg> REG
%token <Asm_x86_logic_syntax.size> BV

%start main
%type <Asm_x86_logic_syntax.prop> main

%right IN
%nonassoc prec_no_else
%nonassoc ELSE
%right IFF IMP
%right OR AOR
%right AND AAND
%nonassoc NOT
%left ADD SUB
%left MUL DIV MOD
%nonassoc unary_minus

%%

main:
| prop EOF { $1 }

prop:
| TRUE  { Ptrue  }
| FALSE { Pfalse } 
| LEFTPAR prop RIGHTPAR { $2 }
| NOT prop        { Pnot $2 }
| prop OR   prop  { Por  ($1, $3) }
| prop AND  prop  { Pand ($1, $3) }
| prop AOR  prop  { Pao  ($1, $3) }
| prop AAND prop  { Paa  ($1, $3) }
| prop IMP  prop  { Pimp ($1, $3) }
| prop IFF  prop  { Piff ($1, $3) }

| IF prop THEN prop  %prec prec_no_else     
    { Pcon($2, $4, None) }
| IF prop THEN prop ELSE prop 
    { Pcon($2, $4, Some $6) }

| expr EQ expr { Peq ($1, $3) }
| expr NE expr { Pne ($1, $3) }
| expr LT expr { Plt ($1, $3) }
| expr LE expr { Ple ($1, $3) }
| expr GT expr { Pgt ($1, $3) }
| expr GE expr { Pge ($1, $3) }

expr:
| arith         { $1 }
| IDENT arith+  { Aapp ($1, $2) }

arith:
| LEFTPAR expr RIGHTPAR        { $2 }
| NEG arith %prec unary_minus  { Aneg $2 }
| INT                          { Acst $1 }
| IDENT                        { Avar $1 }
| reg                          { Areg $1 }
| arith ADD arith              { Aadd ($1, $3) }
| arith MUL arith              { Asub ($1, $3) }
| arith SUB arith              { Amul ($1, $3) }
| arith DIV arith              { Adiv ($1, $3) }
| arith MOD arith              { Amod ($1, $3) }
| LET IDENT EQ arith IN arith  { let loc = Loc.extract ($startpos($2), $endpos($2))
 in Alet (($2, loc), $4, $6) }


reg:
| REG    { $1 }
| REG BV { { $1 with reg_type = Rbitv $2 } }
| REG U  { { $1 with reg_type = Ruint    } }
