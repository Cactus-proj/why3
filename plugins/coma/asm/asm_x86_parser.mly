%{
open Why3
open Lexing
open Asm_x86_syntax
open Asm_x86_error

let reg0 = { register_name = "0";
             register_size = 0}

let create_index ?(imm = Iint(0)) ?(r1 = reg0) ?(r2 = reg0) ?(s=1) ()=
    if s = 1 || s = 2 || s=4 || s=8
    then Oind (imm, r1, r2, s)
    else assert false

let string_to_cc s=
    match s with
        "e" -> E
    |   "ne" -> Ne
    |    "s" -> S
    |   "ns" -> Ns
    |    "g" -> G
    |   "ge" -> Ge
    |    "l" -> L
    |   "le" -> Le
    |    "a" -> A
    |   "ae" -> Ae
    |    "b" -> B
    |   "be" -> Be
    | _      -> assert false
%}

%token X86_DOL X86_EOL
%token X86_BRANCH
%token <string> X86_JMP
%token <int> X86_CMP X86_TEST
%token <int> X86_NOT X86_AND X86_XOR X86_OR
%token <int> X86_SAL X86_SAR X86_SHR
%token <int> X86_ADD X86_SUB X86_INC X86_DEC X86_NEG X86_IMUL X86_LEA
%token X86_IDIVL X86_DIVL X86_CLTD X86_IDIVQ X86_DIVQ X86_CQTO

%token <int> X86_MOV
%token <int * int> X86_MOVS X86_MOVZ
%token X86_MOVABSQ X86_PUSH X86_POP

%token X86_CALL X86_RET 
// X86_LEAVE X86_ENTER

%token <string> X86_ASSERTION

%token X86_TEXT X86_DATA X86_ASCII X86_ASCIZ X86_ZERO X86_GLOBL X86_BSS X86_STRING X86_LONG X86_SPACE
%token <string> X86_UNKNWN

%token <Asm_x86_syntax.register> X86_REG
/* %token <string> TINS */
%token <Asm_x86_syntax.label> X86_LAB
%token <int> X86_INT
%token <string> X86_STR

%start file
%type <Asm_x86_syntax.file> file
%start <unit> dummy

%%
file:
| uses* section* EOF
  { $1, $2 }

uses:
| USE EXPORT tqualid
  { Coma_syntax.Use (Coma_syntax.Puseexport $3) }
| USE boption(IMPORT) n = tqualid q = option(preceded(AS, uident))
  { let loc = floc $startpos $endpos in
    if $2 && q = None then Loc.warning ~loc warn_redundant_import
      "the keyword `import' is redundant here X86_and can be omitted";
    Coma_syntax.Use (Coma_syntax.Puseimport ($2, n, q)) }


section:
| X86_TEXT X86_EOL+ is = list(text_instruction) { Stext is }
| X86_DATA X86_EOL+ dl = list(data_instruction) { Sdata dl}

data_instruction:
|l=X86_LAB COLON X86_EOL* dl=list(directives) { Ddecl(l, dl) }

directives:
|X86_ASCII s=X86_STR X86_EOL+  { (Ascii,  [Estr(s)]) }
|X86_BSS X86_EOL+              { (Bss,    []) }
|X86_ASCIZ s=X86_STR X86_EOL+  { (Asciz,  [Estr(s)]) }
|X86_STRING s=X86_STR X86_EOL+ { (String, [Estr(s)]) }
|X86_SPACE i=X86_INT X86_EOL+  { (Space,  [Eint(i)]) }
|X86_LONG i=X86_INT X86_EOL+   { (Long,   [Eint(i)]) }
|X86_ZERO i=X86_INT X86_EOL+   { (Zero,   [Eint(i)]) }
| X86_GLOBL l=X86_LAB X86_EOL+ { (Globl,  [Elab(l)]) }
|d=X86_UNKNWN el = separated_list(COMMA, dir_expr)  X86_EOL+
                               { (Unknown d, el)}

dir_expr:
|s=X86_STR  { Estr s }
|i=X86_INT  { Eint i }
|l=X86_LAB  { Elab l}

text_instruction:
| a=add_instr X86_EOL+
    { Tinstr(a) }
| a=sub_instr X86_EOL+
    { Tinstr(a) }
| a=neg_instr X86_EOL+
    { Tinstr(a) }
| a=log_ops X86_EOL+
    { Tinstr(a) }
| a=inc_instr X86_EOL+
    { Tinstr(a) }
| a=dec_instr X86_EOL+
    { Tinstr(a) }
| a=mul_instr X86_EOL+
    { Tinstr(a) }
| a=div_instr X86_EOL+
    { Tinstr(a) }
| a=shift_instr X86_EOL+
    { Tinstr(a) }
| a=stack_instr X86_EOL+
    { Tinstr(a) }
| a=mov_instr X86_EOL+
    { Tinstr(a) }
| a=comp_instr X86_EOL+
    { Tinstr(a) }
| a=retcall_instr X86_EOL+
    {Tinstr a}
| X86_BRANCH l=X86_LAB X86_EOL+
    {Tbranch l}
| s=X86_JMP l=X86_LAB X86_EOL+
    { Tjump (string_to_cc s, l)}
| l=X86_LAB COLON X86_EOL*
    { Tlabel l }
| a= X86_ASSERTION X86_EOL+
    { Tassert a }
| d = directives 
    { Tdir d}


(* Instructions *)
%inline retcall_instr:
|X86_RET
    { Ret }
|X86_CALL l=X86_LAB
    { Call l }


(* Arithmetic ops *)
%inline add_instr :
| i=X86_ADD r1=X86_REG COMMA r2 = X86_REG
    { Add( i , Oreg r1, Oreg r2)}
| i=X86_ADD mem=memory COMMA r=X86_REG
    { Add(i, mem, Oreg r) }
| i=X86_ADD r1=X86_REG COMMA a = memory
    { Add( i , Oreg r1 , a)}
| i=X86_ADD con=immediate COMMA r= X86_REG
    { Add(i, con, Oreg r )}
| i=X86_ADD con=immediate COMMA mem=memory
    { Add(i, con, mem)}

%inline sub_instr :
| i=X86_SUB r1=X86_REG COMMA r2 = X86_REG
    { Sub( i , Oreg r1, Oreg r2)}
| i=X86_SUB mem=memory COMMA r=X86_REG
    { Sub(i, mem, Oreg r) }
| i=X86_SUB r1=X86_REG COMMA a = memory
    { Sub( i , Oreg r1 , a)}
| i=X86_SUB con=immediate COMMA r= X86_REG
    { Sub(i, con, Oreg r )}
| i=X86_SUB con=immediate COMMA mem=memory
    { Sub(i, con, mem)}

%inline neg_instr:
|i=X86_NEG mem=memory
    { Neg(i, mem) }
|i=X86_NEG r=X86_REG
    { Neg(i, Oreg r) }

%inline log_ops:
| i=X86_OR r1=X86_REG COMMA r2 = X86_REG
    { Or( i , Oreg r1, Oreg r2) }
| i=X86_OR mem=memory COMMA r=X86_REG
    { Or(i, mem, Oreg r) }
| i=X86_OR r1=X86_REG COMMA a = memory
    { Or( i , Oreg r1 , a) }
| i=X86_OR con=immediate COMMA r= X86_REG
    { Or(i, con, Oreg r ) }
| i=X86_OR con=immediate COMMA mem=memory
    { Or(i, con, mem) }

| i=X86_AND r1=X86_REG COMMA r2 = X86_REG
    { And( i , Oreg r1, Oreg r2) }
| i=X86_AND mem=memory COMMA r=X86_REG
    { And(i, mem, Oreg r) }
| i=X86_AND r1=X86_REG COMMA a = memory
    { And( i , Oreg r1 , a) }
| i=X86_AND con=immediate COMMA r= X86_REG
    { And(i, con, Oreg r ) }
| i=X86_AND con=immediate COMMA mem=memory
    { And(i, con, mem) }

| i=X86_XOR r1=X86_REG COMMA r2 = X86_REG
    { Xor( i , Oreg r1, Oreg r2) }
| i=X86_XOR mem=memory COMMA r=X86_REG
    { Xor(i, mem, Oreg r) }
| i=X86_XOR r1=X86_REG COMMA a = memory
    { Xor( i , Oreg r1 , a) }
| i=X86_XOR con=immediate COMMA r= X86_REG
    { Xor(i, con, Oreg r) }
| i=X86_XOR con=immediate COMMA mem=memory
    { Xor(i, con, mem) }

| i=X86_NOT r=X86_REG
    { Not(i, Oreg r) }
| i=X86_NOT mem=memory
    { Not(i, mem) }


%inline inc_instr:
|i=X86_INC r=X86_REG
    { Inc(i, Oreg r) }
|i=X86_INC mem=memory
    { Inc(i, mem) }

%inline dec_instr:
|i=X86_DEC r=X86_REG
    { Dec(i, Oreg r) }
|i=X86_DEC mem=memory
    { Dec(i, mem) }

%inline mul_instr:
|i=X86_IMUL mem=memory
    { Imul (i, mem, None, None) }
|i=X86_IMUL r=X86_REG
    { Imul (i, Oreg r, None, None) }
|i=X86_IMUL r1=X86_REG COMMA r2=X86_REG
    { Imul(i, Oreg r1, Some(Oreg r2), None) }
|i=X86_IMUL mem=memory COMMA r=X86_REG
    { Imul(i, mem, Some(Oreg r), None) }
|i=X86_IMUL con=immediate COMMA r1=X86_REG COMMA r2=X86_REG
    { Imul(i, con, Some(Oreg r1), Some(Oreg r2)) }
|i=X86_IMUL con=immediate COMMA mem=memory COMMA r=X86_REG
    { Imul(i, con, Some mem, Some (Oreg r)) }


%inline div_instr:
|X86_IDIVL r=X86_REG
    { Idiv(32, Oreg r) }
|X86_IDIVL mem=memory
    { Idiv(32, mem) }
|X86_IDIVL imm=immediate
    { Idiv(32, imm) }
|X86_IDIVQ r=X86_REG
    { Idiv(64, Oreg r) }
|X86_IDIVQ mem=memory
    { Idiv(64, mem) }
|X86_IDIVQ imm=immediate
    { Idiv(64, imm) }
|X86_DIVL r=X86_REG
    { Div(32, Oreg r) }
|X86_DIVL mem=memory
    { Div(32, mem) }
|X86_DIVL imm=immediate
    { Div(32, imm) }
|X86_DIVQ r=X86_REG
    { Div(64, Oreg r) }
|X86_DIVQ mem=memory
    { Div(64, mem) }
|X86_DIVQ imm=immediate
    { Div(64, imm) }

(* Shift ops *)

%inline shift_instr:
| X86_CQTO
    { Cqto }
| X86_CLTD
    { Cltd }

|i=X86_SAL imm=immediate COMMA r=X86_REG
    { Sal(i, imm, Oreg r ) }
|i=X86_SAL imm=immediate COMMA mem=memory
    { Sal(i, imm, mem) }
|i=X86_SAR imm=immediate COMMA r=X86_REG
    { Sar(i, imm, Oreg r ) }
|i=X86_SAR imm=immediate COMMA mem=memory
    { Sar(i, imm, mem) }
|i=X86_SHR imm=immediate COMMA r=X86_REG
    { Shr(i, imm, Oreg r ) }
|i=X86_SHR imm=immediate COMMA mem=memory
    { Shr(i, imm, mem) }

(* X86_Data movement ops *)

%inline stack_instr:
|X86_POP m=memory
    {Pop m}
|X86_POP r=X86_REG
    {Pop (Oreg r)}
|X86_PUSH r=X86_REG
    { Push (Oreg r)}
|X86_PUSH mem=memory
    {    Push mem}
|X86_PUSH i=immediate
    {    Push i}

%inline mov_instr:
|i=X86_LEA m=memory COMMA r=X86_REG
    {    Lea(i, m, Oreg r)}

|i=X86_MOV r1=X86_REG COMMA r2=X86_REG
    {    Mov(i, Oreg r1, Oreg r2)}
|i=X86_MOV r=X86_REG COMMA m=memory
    {    Mov(i, Oreg r, m)}
|i=X86_MOV m=memory COMMA r=X86_REG
    {    Mov(i, m, Oreg r)}
|i=X86_MOV imm=immediate COMMA r=X86_REG
    {    Mov(i, imm, Oreg r)}
|i=X86_MOV imm=immediate COMMA mem=memory
    {    Mov(i, imm, mem)}

|X86_MOVABSQ i=immediate r=X86_REG
    {Movabs(64, i,  Oreg r)}

|i=X86_MOVS r1=X86_REG COMMA r2=X86_REG
    {    Movs(fst i, snd i, Oreg r1, Oreg r2)}
|i=X86_MOVS  r=X86_REG COMMA m=memory
    {    Movs(fst i, snd i, Oreg r, m)}
|i=X86_MOVS  m=memory COMMA r=X86_REG
    {    Movs(fst i, snd i, m, Oreg r)}
|i=X86_MOVS  imm=immediate COMMA r=X86_REG
    {    Movs(fst i, snd i, imm, Oreg r)}
|i=X86_MOVS  imm=immediate COMMA mem=memory
    {    Movs(fst i, snd i, imm, mem)}

|i=X86_MOVZ r1=X86_REG COMMA r2=X86_REG
    {    Movz(fst i, snd i, Oreg r1, Oreg r2)}
|i=X86_MOVZ  r=X86_REG COMMA m=memory
    {    Movz(fst i, snd i, Oreg r, m)}
|i=X86_MOVZ  m=memory COMMA r=X86_REG
    {    Movz(fst i, snd i, m, Oreg r)}
|i=X86_MOVZ  imm=immediate COMMA r=X86_REG
    {    Movz(fst i, snd i, imm, Oreg r)}
|i=X86_MOVZ  imm=immediate COMMA mem=memory
    {    Movz(fst i, snd i, imm, mem)}

(* Comparators *)

%inline comp_instr:
| i=X86_CMP r1=X86_REG COMMA r2 = X86_REG
    {     Cmp( i , Oreg r1, Oreg r2)}
| i=X86_CMP mem=memory COMMA r=X86_REG
    { Cmp(i, mem, Oreg r) }
| i=X86_CMP r1=X86_REG COMMA a = memory
    { Cmp( i , Oreg r1 , a)}
| i=X86_CMP con=immediate COMMA r= X86_REG
    { Cmp(i, con, Oreg r )}
| i=X86_CMP con=immediate COMMA mem=memory
    { Cmp(i, con, mem)}

| i=X86_TEST r1=X86_REG COMMA r2 = X86_REG
    { Test( i , Oreg r1, Oreg r2)}
| i=X86_TEST mem=memory COMMA r=X86_REG
    { Test(i, mem, Oreg r) }
| i=X86_TEST r1=X86_REG COMMA a = memory
    { Test( i , Oreg r1 , a)}
| i=X86_TEST con=immediate COMMA r= X86_REG
    { Test(i, con, Oreg r )}
| i=X86_TEST con=immediate COMMA mem=memory
    { Test(i, con, mem)}
(* Valeur memoire *)



immediate:
| X86_DOL i=imm_val { Oimm i }


imm_val:
| l = X86_LAB {Ilab l}
| i = X86_INT {Iint i}

%inline memory:
| LEFTPAR r1=X86_REG RIGHTPAR
    { create_index ~r1 () }
| imm=imm_val LEFTPAR r1 = X86_REG RIGHTPAR
    { create_index ~imm ~r1  ()}
| LEFTPAR r1=X86_REG COMMA r2=X86_REG RIGHTPAR
    { create_index ~r1 ~r2  ()}
| imm=imm_val LEFTPAR r1=X86_REG COMMA r2=X86_REG RIGHTPAR
    { create_index ~imm ~r1 ~r2 () }
| LEFTPAR COMMA r2=X86_REG s=X86_INT RIGHTPAR
    { create_index ~r2 ~s () }
| imm=imm_val LEFTPAR COMMA r2=X86_REG COMMA s=X86_INT RIGHTPAR
    { create_index ~imm ~r2 ~s () }
| LEFTPAR r1=X86_REG COMMA r2=X86_REG COMMA s=X86_INT RIGHTPAR
    {create_index ~r1 ~r2 ~s () }
|imm=imm_val LEFTPAR r1=X86_REG COMMA r2=X86_REG COMMA s=X86_INT RIGHTPAR
    {create_index ~imm ~r1 ~r2 ~s ()}

/* silent Menhir's errors about unreachable non terminal symbols */

dummy:
| module_head_parsing_only scope_head_parsing_only dummy_decl* EOF
    { }

dummy_decl:
| meta_decl {}
| use_clone_parsing_only {}
| prog_decl {}
| pure_decl {}
