%{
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
        |   "ne" -> NE
        |    "s" -> S
        |   "ns" -> NS
        |    "g" -> G
        |   "ge" -> GE
        |    "l" -> L
        |   "le" -> LE
        |    "a" -> A
        |   "ae" -> AE
        |    "b" -> B
        |   "be" -> BE
        | _      -> assert false
%}

%token EOF EOL

%token COMMA LPAR RPAR COLON DOL
%token BRANCH   
%token <string> JMP
%token <int> CMP TEST
%token <int> NOT AND XOR OR
%token <int> SAL SAR SHR
%token <int> ADD SUB INC DEC NEG IMUL LEA
%token IDIVL DIVL CLTD IDIVQ DIVQ CQTO

%token <int> MOV 
%token <int * int> MOVS MOVZ
%token MOVABSQ PUSH POP

%token CALL RET LEAVE ENTER

%token <string> ASSERTION

%token TEXT DATA ASCII ASCIZ ZERO GLOBL BSS STRING LONG SPACE 


%token <Asm_x86_syntax.register> REG
/* %token <string> TINS */
%token <Asm_x86_syntax.label> LAB
%token <int> INT 
%token <string> STR

%start file
%type <Asm_x86_syntax.file> file

%%
file:
| s=list(section) EOF {s}
    
section:
| TEXT EOL+ is = list(text_instruction) { Stext is }
| DATA EOL+ dl = list(data_instruction) { Sdata dl}

data_instruction:
|l=LAB COLON EOL* dl=list(data_directives) { Ddecl(l, dl) }

data_directives:
|ASCII s=STR EOL+  {(Ascii, [Estr(s)])}
|BSS EOL+          {(Bss, [Enone])}
|ASCIZ s=STR EOL+  {(Asciz, [Estr(s)])}
|STRING s=STR EOL+ {(String, [Estr(s)])}
|SPACE i=INT EOL+  {(Space, [Eint(i)])}
|LONG i=INT EOL+   {(Long, [Eint(i)])}
|ZERO i=INT EOL+   {(Zero, [Eint(i)])}

text_instruction:
| a=add_instr EOL+
    { Tinstr(a) }
| a=sub_instr EOL+
    { Tinstr(a) }
| a=neg_instr EOL+
    { Tinstr(a) }
| a=log_ops EOL+
    { Tinstr(a) }
| a=inc_instr EOL+
    { Tinstr(a) }
| a=dec_instr EOL+
    { Tinstr(a) }
| a=mul_instr EOL+
    { Tinstr(a) }
| a=div_instr EOL+
    { Tinstr(a) }
| a=shift_instr EOL+
    { Tinstr(a) }
| a=stack_instr EOL+
    { Tinstr(a) }
| a=mov_instr EOL+
    { Tinstr(a) }
| a=comp_instr EOL+
    { Tinstr(a) }
| a=retcall_instr EOL+
    {Tinstr a}
| BRANCH l=LAB EOL+
    {Tbranch l}
| s=JMP l=LAB EOL+
    { Tjump (string_to_cc s, l)}
| l=LAB COLON EOL*
    { Tlabel l }
| a= ASSERTION EOL+
    { Tassert a }
| GLOBL l=LAB EOL+
    { Tdir(Globl, [Estr(l)])}


(* Instructions *)
%inline retcall_instr:
|RET 
    {Ret}
|CALL l=LAB
    {Call l}
(* Arithmetic ops *)
%inline add_instr : 
| i=ADD r1=REG COMMA r2 = REG 
    { Add( i , Oreg r1, Oreg r2)}
| i=ADD mem=memory COMMA r=REG
    { Add(i, mem, Oreg r) }
| i=ADD r1=REG COMMA a = memory 
    { Add( i , Oreg r1 , a)}
| i=ADD con=immediate COMMA r= REG
    { Add(i, con, Oreg r )}
| i=ADD con=immediate COMMA mem=memory
    { Add(i, con, mem)}

%inline sub_instr : 
| i=SUB r1=REG COMMA r2 = REG 
    { Sub( i , Oreg r1, Oreg r2)}
| i=SUB mem=memory COMMA r=REG
    { Sub(i, mem, Oreg r) }
| i=SUB r1=REG COMMA a = memory 
    { Sub( i , Oreg r1 , a)}
| i=SUB con=immediate COMMA r= REG
    { Sub(i, con, Oreg r )}
| i=SUB con=immediate COMMA mem=memory
    { Sub(i, con, mem)}

%inline neg_instr:
|i=NEG mem=memory
    {Neg(i, mem)}
|i=NEG r=REG
    {Neg(i, Oreg r)}

%inline log_ops:
| i=OR r1=REG COMMA r2 = REG 
    { Or( i , Oreg r1, Oreg r2)}
| i=OR mem=memory COMMA r=REG
    { Or(i, mem, Oreg r) }
| i=OR r1=REG COMMA a = memory 
    { Or( i , Oreg r1 , a)}
| i=OR con=immediate COMMA r= REG
    { Or(i, con, Oreg r )}
| i=OR con=immediate COMMA mem=memory
    { Or(i, con, mem)}
    
| i=AND r1=REG COMMA r2 = REG 
    { And( i , Oreg r1, Oreg r2)}
| i=AND mem=memory COMMA r=REG
    { And(i, mem, Oreg r) }
| i=AND r1=REG COMMA a = memory 
    { And( i , Oreg r1 , a)}
| i=AND con=immediate COMMA r= REG
    { And(i, con, Oreg r )}
| i=AND con=immediate COMMA mem=memory
    { And(i, con, mem)}

| i=XOR r1=REG COMMA r2 = REG 
    { Xor( i , Oreg r1, Oreg r2)}
| i=XOR mem=memory COMMA r=REG
    { Xor(i, mem, Oreg r) }
| i=XOR r1=REG COMMA a = memory 
    { Xor( i , Oreg r1 , a)}
| i=XOR con=immediate COMMA r= REG
    { Xor(i, con, Oreg r )}
| i=XOR con=immediate COMMA mem=memory
    { Xor(i, con, mem)}

| i=NOT r=REG
    { Not(i, Oreg r)}
| i=NOT mem=memory
    { Not(i, mem)}


%inline inc_instr:
|i=INC r=REG 
    { Inc(i, Oreg r) }
|i=INC mem=memory
    { Inc(i, mem) }

%inline dec_instr:
|i=DEC r=REG 
    { Dec(i, Oreg r) }
|i=DEC mem=memory
    { Dec(i, mem) }

%inline mul_instr:
|i=IMUL mem=memory 
    {Imul (i, mem, None, None) }
|i=IMUL r=REG
    {Imul (i, Oreg r, None, None)}
|i=IMUL r1=REG COMMA r2=REG   
    { Imul(i, Oreg r1, Some(Oreg r2), None) }
|i=IMUL mem=memory COMMA r=REG
    { Imul(i, mem, Some(Oreg r), None) }
|i=IMUL con=immediate COMMA r1=REG COMMA r2=REG
    { Imul(i, con, Some(Oreg r1), Some(Oreg r2)) }
|i=IMUL con=immediate COMMA mem=memory COMMA r=REG
    { Imul(i, con, Some mem, Some (Oreg r)) }


%inline div_instr:
|IDIVL r=REG
    { Idiv(32, Oreg r) }
|IDIVL mem=memory
    { Idiv(32, mem) }
|IDIVL imm=immediate
    { Idiv(32, imm) }
|IDIVQ r=REG
    { Idiv(64, Oreg r) }
|IDIVQ mem=memory
    { Idiv(64, mem) }
|IDIVQ imm=immediate
    { Idiv(64, imm) }
|DIVL r=REG
    { Div(32, Oreg r) }
|DIVL mem=memory
    { Div(32, mem) }
|DIVL imm=immediate
    { Div(32, imm) }
|DIVQ r=REG
    { Div(64, Oreg r) }
|DIVQ mem=memory
    { Div(64, mem) }
|DIVQ imm=immediate
    { Div(64, imm) }

(* Shift ops *)

%inline shift_instr:
| CQTO
    { Cqto }
| CLTD
    { Cltd }

|i=SAL imm=immediate COMMA r=REG
    { Sal(i, imm, Oreg r ) }
|i=SAL imm=immediate COMMA mem=memory
    { Sal(i, imm, mem) }
|i=SAR imm=immediate COMMA r=REG
    { Sar(i, imm, Oreg r ) }
|i=SAR imm=immediate COMMA mem=memory
    { Sar(i, imm, mem) }
|i=SHR imm=immediate COMMA r=REG
    { Shr(i, imm, Oreg r ) }
|i=SHR imm=immediate COMMA mem=memory
    { Shr(i, imm, mem) }

(* Data movement ops *)

%inline stack_instr:
|POP m=memory
    {Pop m}
|POP r=REG
    {Pop (Oreg r)}
|PUSH r=REG
    { Push (Oreg r)}
|PUSH mem=memory
    {Push mem}
|PUSH i=immediate
    {Push i}

%inline mov_instr:
|i=LEA m=memory COMMA r=REG
    {Lea(i, m, Oreg r)}

|i=MOV r1=REG COMMA r2=REG
    {Mov(i, Oreg r1, Oreg r2)}
|i=MOV r=REG COMMA m=memory
    {Mov(i, Oreg r, m)}
|i=MOV m=memory COMMA r=REG 
    {Mov(i, m, Oreg r)}
|i=MOV imm=immediate COMMA r=REG
    {Mov(i, imm, Oreg r)}
|i=MOV imm=immediate COMMA mem=memory
    {Mov(i, imm, mem)}

|MOVABSQ i=immediate r=REG
    {Movabs(64, i,  Oreg r)}

|i=MOVS r1=REG COMMA r2=REG
    {Movs(fst i, snd i, Oreg r1, Oreg r2)}
|i=MOVS  r=REG COMMA m=memory
    {Movs(fst i, snd i, Oreg r, m)}
|i=MOVS  m=memory COMMA r=REG 
    {Movs(fst i, snd i, m, Oreg r)}
|i=MOVS  imm=immediate COMMA r=REG
    {Movs(fst i, snd i, imm, Oreg r)}
|i=MOVS  imm=immediate COMMA mem=memory
    {Movs(fst i, snd i, imm, mem)}

|i=MOVZ r1=REG COMMA r2=REG
    {Movz(fst i, snd i, Oreg r1, Oreg r2)}
|i=MOVZ  r=REG COMMA m=memory
    {Movz(fst i, snd i, Oreg r, m)}
|i=MOVZ  m=memory COMMA r=REG 
    {Movz(fst i, snd i, m, Oreg r)}
|i=MOVZ  imm=immediate COMMA r=REG
    {Movz(fst i, snd i, imm, Oreg r)}
|i=MOVZ  imm=immediate COMMA mem=memory
    {Movz(fst i, snd i, imm, mem)}

(* Comparators *)

%inline comp_instr:
| i=CMP r1=REG COMMA r2 = REG 
    { Cmp( i , Oreg r1, Oreg r2)}
| i=CMP mem=memory COMMA r=REG
    { Cmp(i, mem, Oreg r) }
| i=CMP r1=REG COMMA a = memory 
    { Cmp( i , Oreg r1 , a)}
| i=CMP con=immediate COMMA r= REG
    { Cmp(i, con, Oreg r )}
| i=CMP con=immediate COMMA mem=memory
    { Cmp(i, con, mem)}

| i=TEST r1=REG COMMA r2 = REG 
    { Test( i , Oreg r1, Oreg r2)}
| i=TEST mem=memory COMMA r=REG
    { Test(i, mem, Oreg r) }
| i=TEST r1=REG COMMA a = memory 
    { Test( i , Oreg r1 , a)}
| i=TEST con=immediate COMMA r= REG
    { Test(i, con, Oreg r )}
| i=TEST con=immediate COMMA mem=memory
    { Test(i, con, mem)}
(* Valeur memoire *)



immediate:
| DOL i=imm_val { Oimm i }


imm_val:
| l = LAB {Ilab l}
| i = INT {Iint i}

%inline memory:
| LPAR r1=REG RPAR 
    { create_index ~r1 () }
| imm=imm_val LPAR r1 = REG RPAR
    { create_index ~imm ~r1  ()}
| LPAR r1=REG COMMA r2=REG RPAR
    { create_index ~r1 ~r2  ()}
| imm=imm_val LPAR r1=REG COMMA r2=REG RPAR
    { create_index ~imm ~r1 ~r2 () }
| LPAR COMMA r2=REG s=INT RPAR
    { create_index ~r2 ~s () }
| imm=imm_val LPAR COMMA r2=REG COMMA s=INT RPAR 
    { create_index ~imm ~r2 ~s () }
| LPAR r1=REG COMMA r2=REG COMMA s=INT RPAR
    {create_index ~r1 ~r2 ~s () }
|imm=imm_val LPAR r1=REG COMMA r2=REG COMMA s=INT RPAR
    {create_index ~imm ~r1 ~r2 ~s ()}

