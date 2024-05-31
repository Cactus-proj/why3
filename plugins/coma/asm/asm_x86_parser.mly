%{
open Why3
open Asm_x86_syntax

let reg0 = { register_name = "0";
             register_size = 0}

let create_index ?(imm = Iint(0)) ?(r1 = reg0) ?(r2 = reg0) ?(s=1) () =
    if s = 1 || s = 2 || s=4 || s=8
    then Oind (imm, r1, r2, s)
    else assert false

let string_to_cc s =
    match s with
    |    "e" -> E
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



let mk_text_instr i loc =
    { text_instr_desc = i;
      text_instr_loc =  Loc.extract loc}

let mk_data_instr d loc =
    { data_instr_desc = d;
      data_instr_loc = Loc.extract loc}
%}

%token X86_DOL X86_EOL
%token X86_JMP
%token <string> X86_BRANCH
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

%token <string> X86_ASSERT X86_INVARIANT X86_ASSUMES  

%token X86_TEXT X86_DATA X86_ASCII X86_ASCIZ X86_ZERO X86_GLOBL X86_BSS X86_STRING X86_LONG X86_SPACE
%token <string> X86_UNKNWN X86_USE

%token <Asm_x86_syntax.register> X86_REG
%token <string> X86_LAB X86_LLAB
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
| X86_USE X86_EOL+
  {
    let open Ptree in
    let rec f : string list -> qualid = function
      | [t]  -> Qident (mk_id t $startpos $endpos)
      | h::t -> Qdot (f t, mk_id h $startpos $endpos)
      | [] -> assert false in
    let tq : qualid =
      String.split_on_char '.' $1
      |> List.rev
      |> f in
    Coma_syntax.Use (Coma_syntax.Puseimport (false, tq, None))
  }


section:
| X86_TEXT X86_EOL+ is = list(text_instruction) { Stext is }
| X86_DATA X86_EOL+ dl = list(data_instruction) { Sdata dl }

data_instruction:
| d=data_instruction_desc       { mk_data_instr d $loc }

data_instruction_desc:
| l=label COLON X86_EOL* dl=list(directives) { Ddecl(l, dl) }

directives:
| X86_ASCII s=X86_STR X86_EOL+  { (Ascii,  [Estr(s)]) }
| X86_BSS X86_EOL+              { (Bss,    []) }
| X86_ASCIZ s=X86_STR X86_EOL+  { (Asciz,  [Estr(s)]) }
| X86_STRING s=X86_STR X86_EOL+ { (String, [Estr(s)]) }
| X86_SPACE i=X86_INT X86_EOL+  { (Space,  [Eint(i)]) }
| X86_LONG i=X86_INT X86_EOL+   { (Long,   [Eint(i)]) }
| X86_ZERO i=X86_INT X86_EOL+   { (Zero,   [Eint(i)]) }
| X86_GLOBL l=label X86_EOL+    { (Globl,  [Elab(l)]) }
| l=X86_UNKNWN el = separated_list(COMMA, dir_expr) X86_EOL+
                                { (Unknown l, el) }

dir_expr:
| s=X86_STR  { Estr s }
| i=X86_INT  { Eint i }
| l=label    { Elab l }

text_instruction:
| t=text_instruction_desc           { mk_text_instr t $loc}

text_instruction_desc:
| o=text_ops X86_EOL+              { Tinstr o }
| X86_JMP l=label X86_EOL+         { Tjump l }
| s=X86_BRANCH l=label X86_EOL+    { Tbranch (string_to_cc s, l) }
| l=label COLON X86_EOL*           { Tlabel l }
| l=X86_LLAB X86_EOL*              { Tlabel (l, Loc.extract $loc) }
| a=X86_ASSERT X86_EOL*            { Tlogic (Lassert a) }
| a=X86_INVARIANT X86_EOL*         { Tlogic (Linvariant a) }
| a=X86_ASSUMES X86_EOL*           { Tlogic (Lassumes a) }
| d=directives                     { Tdir d }


text_ops:
(* no operands *)
| X86_CLTD                    { Cltd }
| X86_CQTO                    { Cqto }
| X86_RET                     { Ret }

(* 1 operand *)
|   X86_CALL o=label          { Call o }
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

label:
|l=X86_LAB {l, Loc.extract $loc}
(* Valeur memoire *)

s:
| i=imm       { i }
| r=X86_REG   { Oreg r }
| mem=m       { mem }

d:
| mem=m       { mem }
| r=X86_REG   { Oreg r }

r:
| r=X86_REG   { Oreg r }

imm:
| X86_DOL i=imm_val { Oimm i }

imm_val:
| l = X86_LAB {Ilab (l, Loc.extract $loc)}
| i = X86_INT {Iint i}

m:
| LEFTPAR r1=X86_REG RIGHTPAR
    { create_index ~r1 () }
| imm=imm_val LEFTPAR r1 = X86_REG RIGHTPAR
    { create_index ~imm ~r1 () }
| LEFTPAR r1=X86_REG COMMA r2=X86_REG RIGHTPAR
    { create_index ~r1 ~r2 () }
| imm=imm_val LEFTPAR r1=X86_REG COMMA r2=X86_REG RIGHTPAR
    { create_index ~imm ~r1 ~r2 () }
| LEFTPAR COMMA r2=X86_REG s=X86_INT RIGHTPAR
    { create_index ~r2 ~s () }
| imm=imm_val LEFTPAR COMMA r2=X86_REG COMMA s=X86_INT RIGHTPAR
    { create_index ~imm ~r2 ~s () }
| LEFTPAR r1=X86_REG COMMA r2=X86_REG COMMA s=X86_INT RIGHTPAR
    { create_index ~r1 ~r2 ~s () }
| imm=imm_val LEFTPAR r1=X86_REG COMMA r2=X86_REG COMMA s=X86_INT RIGHTPAR
    { create_index ~imm ~r1 ~r2 ~s () }

/* silent Menhir's errors about unreachable non terminal symbols */

dummy:
| module_head_parsing_only scope_head_parsing_only dummy_decl* EOF
    { }

dummy_decl:
| meta_decl {}
| use_clone_parsing_only {}
| prog_decl {}
| pure_decl {}
