%{
open Why3
open Asm_x86_syntax
open Asm_x86_error

let reg0 = { register_name = "0";
             register_size = 0}

let create_index ?(imm = Iint(0)) ?(r1 = reg0) ?(r2 = reg0) ?(s=1) ()=
    if s = 1 || s = 2 || s=4 || s=8
    then Oind (imm, r1, r2, s)
    else assert false

let char_to_int c = 
    match c with
          '0' -> 0
        | '1' -> 1
        | '2' -> 2
        | '3' -> 3
        | '4' -> 4
        | '5' -> 5
        | '6' -> 6
        | '7' -> 7
        | '8' -> 8
        | '9' -> 9
        | _ -> assert false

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

let local_symbol_counter=
    [|0; 0; 0; 0; 0;
      0; 0; 0; 0; 0|]

let inc_cell sn = 
    let n = char_to_int sn in
    local_symbol_counter.(n) <- local_symbol_counter.(n) + 1

let get_cell sn =
    let n = char_to_int sn in
    local_symbol_counter.(n)

let transform_local_name (n, forward)=
    if forward then
        Printf.sprintf "%c%c%d" n '\001' ((get_cell n) + 1)
    else 
        let num = get_cell n in
        if num <> 0 then
            Printf.sprintf "%c%c%d" n '\001' num
        else 
            undefined_back_ref n

%}

%token X86_DOL X86_EOL
%token X86_BRANCH
%token <string> X86_JMP
%token <int> X86_CMP X86_TEST
%token <int> X86_NOT X86_AND X86_XOR X86_OR
%token <int> X86_SAL X86_SAR X86_SHR
%token <int> X86_ADD X86_SUB X86_INC X86_DEC X86_NEG X86_IMUL X86_LEA
%token <int> X86_DIV X86_IDIV
%token X86_CLTD X86_CQTO

%token <int> X86_MOV X86_PUSH  X86_POP X86_MOVABS
%token <int * int> X86_MOVS X86_MOVZ

%token X86_CALL X86_RET 
// X86_LEAVE X86_ENTER

%token <string> X86_ASSERTION

%token X86_TEXT X86_DATA X86_ASCII X86_ASCIZ X86_ZERO X86_GLOBL X86_BSS X86_STRING X86_LONG X86_SPACE
%token <string> X86_UNKNWN

%token <Asm_x86_syntax.register> X86_REG
%token <Asm_x86_syntax.label> X86_LAB
%token <int> X86_INT
%token <string> X86_STR
%token <char * bool> X86_LOCSYM 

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
|X86_GLOBL l=X86_LAB X86_EOL+ { (Globl,  [Elab(l)]) }
|l=X86_UNKNWN el = separated_list(COMMA, dir_expr)  X86_EOL+
                               { (Unknown l, el)}

dir_expr:
|s=X86_STR  { Estr s }
|i=X86_INT  { Eint i }
|l=X86_LAB  { Elab l}

text_instruction:
| o=text_ops X86_EOL+              { Tinstr o }
| X86_BRANCH l=X86_LAB X86_EOL+    { Tbranch l }
| X86_BRANCH n=X86_LOCSYM X86_EOL+ { Tbranch (transform_local_name n) }
| s=X86_JMP l=X86_LAB X86_EOL+     { Tjump (string_to_cc s, l)}
| s=X86_JMP n=X86_LOCSYM X86_EOL+  { Tjump (string_to_cc s, transform_local_name n )}   
| l=X86_LAB COLON X86_EOL*         { Tlabel l }
| n=X86_LOCSYM X86_EOL*            { inc_cell (fst n); Tlabel (transform_local_name n ) }
| a=X86_ASSERTION X86_EOL+         { Tassert a }
| d=directives                     { Tdir d }

text_ops:
(* no operands *)
| X86_CLTD                    { Cltd }
| X86_CQTO                    { Cqto }  
| X86_RET                     { Ret }

(* 1 operand *)
|   X86_CALL o=l              { Call o }
| i=X86_NEG  o=d              { Neg (i, o) }
| i=X86_INC  o=d              { Inc (i, o) }
| i=X86_DEC  o=d              { Dec (i, o) }
| i=X86_NOT  o=d              { Not (i, o) }
| i=X86_IDIV o=d              { Idiv(i, o) }
| i=X86_DIV  o=d              { Div (i, o) }
| i=X86_PUSH o=s              { Push(i, o) }
| i=X86_POP  o=d              { Pop (i, o) }
| i=X86_IMUL o=d              { Imul(i, o, None, None) }

(* 2 operands *)
| i=X86_CMP     o1=s   COMMA o2=d  { Cmp   (i, o1, o2) }
| i=X86_TEST    o1=s   COMMA o2=d  { Test  (i, o1, o2) }
| i=X86_ADD     o1=s   COMMA o2=d  { Add   (i, o1, o2) }
| i=X86_SUB     o1=s   COMMA o2=d  { Sub   (i, o1, o2) }
| i=X86_AND     o1=s   COMMA o2=d  { And   (i, o1, o2) }
| i=X86_XOR     o1=s   COMMA o2=d  { Xor   (i, o1, o2) }
| i=X86_OR      o1=s   COMMA o2=d  { Or    (i, o1, o2) }
| i=X86_SAL     o1=imm COMMA o2=d  { Sal   (i, o1, o2) }
| i=X86_SAR     o1=imm COMMA o2=d  { Sar   (i, o1, o2) }
| i=X86_SHR     o1=imm COMMA o2=d  { Shr   (i, o1, o2) }
| i=X86_LEA     o1=m   COMMA o2=r  { Lea   (i, o1, o2) }
| i=X86_MOV     o1=s   COMMA o2=d  { Mov   (i, o1, o2) }
| i=X86_MOVABS  o1=imm COMMA o2=r  { Movabs(i, o1, o2) }
| i=X86_MOVS    o1=s   COMMA o2=d  { Movs  (fst i, snd i, o1, o2) }
| i=X86_MOVZ    o1=s   COMMA o2=d  { Movz  (fst i, snd i, o1, o2) }
| i=X86_IMUL    o1=d   COMMA o2=r  { Imul  (i, o1, Some o2, None) }

(* 3 operands*)
| i=X86_IMUL o1=imm COMMA o2=d COMMA o3=r
                                { Imul(i, o1, Some o2, Some o3) }


(* Valeur memoire *)

s:
| i=imm       { i }
| r=X86_REG   { Oreg r }
| mem=m       { mem }

d:
| mem=m       { mem }
| r=X86_REG   { Oreg r }

l:
| l=X86_LAB   { l }

r:
| r=X86_REG   { Oreg r }

imm:
| X86_DOL i=imm_val { Oimm i }

imm_val:
| l = X86_LAB {Ilab l}
| i = X86_INT {Iint i}

 m:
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
| imm=imm_val LEFTPAR r1=X86_REG COMMA r2=X86_REG COMMA s=X86_INT RIGHTPAR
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
