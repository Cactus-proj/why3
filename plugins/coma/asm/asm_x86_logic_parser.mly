%{
(* open Why3 *)
open Asm_x86_logic_syntax
%}

%token LEFTPAR RIGHTPAR
%token EQ NE LT GT LE GE
%token NOT OR AND
%token ADD SUB MUL DIV MOD NEG
%token EOF

%token <int> INT

%token <Asm_x86_logic_syntax.reg> REG

%start main
%type <Asm_x86_logic_syntax.prop> main

// %nonassoc LET VAL EXCEPTION
// %nonassoc prec_no_else
// %nonassoc ELSE
// %right BY SO
%right OR
%right AND
%nonassoc NOT
// %right EQ NE LT GT LE GE
%left ADD SUB
%left MUL DIV MOD
// %nonassoc AT OLD
// %nonassoc INT
%nonassoc unary_minus

%%

main:
| prop EOF { $1 }

prop:

| LEFTPAR prop RIGHTPAR { $2 }
| NOT prop       { Pnot $2 }
| prop OR  prop  { Por  ($1, $3) }
| prop AND prop  { Pand ($1, $3) }

| arith EQ arith { Peq ($1, $3) }
| arith NE arith { Pne ($1, $3) }
| arith LT arith { Plt ($1, $3) }
| arith LE arith { Ple ($1, $3) }
| arith GT arith { Pgt ($1, $3) }
| arith GE arith { Pge ($1, $3) }

arith:
| LEFTPAR arith RIGHTPAR { $2 }
| NEG arith %prec unary_minus { Aneg $2 }
| INT             { Acst $1 }
| REG             { Areg $1 }
| arith ADD arith { Aadd ($1, $3) }
| arith MUL arith { Asub ($1, $3) }
| arith SUB arith { Amul ($1, $3) }
| arith DIV arith { Adiv ($1, $3) }
| arith MOD arith { Amod ($1, $3) }
