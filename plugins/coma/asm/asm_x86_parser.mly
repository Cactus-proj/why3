%{
open Asm_x86_syntax

let () = Exn_printer.register (fun fmt exn -> match exn with
  | Error -> Format.pp_print_string fmt "syntax error"
  | _ -> raise exn)

let reg0 = { register_name = "zero64"; register_size = 0 }

let create_index ?(imm=Iint 0) ?(r1=reg0) ?(r2=reg0) ?(s=1) () =
  match s with
  | 1 | 2 | 4 | 8 -> Oind (imm, r1, r2, s)
  | _ -> failwith "TODO <error message>" (* TODO use registered exception *)

let string_to_cc = function
    | "e"  | "z"  -> E
    | "ne" | "nz" -> Ne
    | "s"  -> S
    | "ns" -> Ns
    | "g"  -> G
    | "ge" -> Ge
    | "l"  -> L
    | "le" -> Le
    | "a"  -> A
    | "ae" -> Ae
    | "b"  -> B
    | "be" -> Be
    | _    -> assert false

let mk_text_instr i loc =
  { text_instr_desc = i;
    text_instr_loc  = Loc.extract loc}

let mk_data_instr d loc =
  { data_instr_desc = d;
    data_instr_loc  = Loc.extract loc}
%}

%token <string> ATTRIBUTE
%token COMMA LEFTPAR RIGHTPAR COLON EOF
%token X86_DOL X86_EOL
%token X86_JMP
%token <string> X86_BRANCH
%token <int> X86_CMP X86_TEST
%token <int> X86_NOT X86_AND X86_ANDN X86_XOR X86_OR
%token <int> X86_SAL X86_SAR X86_SHR
%token <int> X86_ADD X86_SUB X86_INC X86_DEC X86_NEG X86_IMUL X86_LEA
%token <int> X86_DIV X86_IDIV
%token X86_CLTD X86_CQTO

%token <int> X86_MOV X86_PUSH  X86_POP X86_MOVABS
%token <int * int> X86_MOVS X86_MOVZ

%token X86_CALL X86_RET
// X86_LEAVE X86_ENTER

%token <string> X86_ASSERT X86_INVARIANT X86_ASSUME X86_HAVOC

%token X86_TEXT X86_DATA X86_ASCII X86_ASCIZ X86_ZERO X86_GLOBL X86_BSS X86_STRING X86_LONG X86_SPACE
%token <string> X86_UNKNWN X86_USE

%token <Asm_x86_syntax.register> X86_REG
%token <string> X86_LAB X86_LLAB
%token <int> X86_INT
%token <string> X86_STR

%type <Asm_x86_syntax.file> file
%start file

%%

file:
| uses* section* EOF
  { $1, $2 }

uses:
| X86_USE X86_EOL*
  {
    let tq = String.split_on_char '.' $1 |> Ptree_helpers.qualid in
    Coma_syntax.Use (Coma_syntax.Puseimport (false, tq, None))
  }


section:
| X86_TEXT X86_EOL+ is=text_instruction* { Stext is }
| X86_DATA X86_EOL+ dl=data_instruction* { Sdata dl }

data_instruction:
| d=data_instruction_desc       { mk_data_instr d $loc }

data_instruction_desc:
| l=label COLON X86_EOL* dl=list(directives) { Ddecl(l, dl) }

directives:
| X86_ASCII  s=X86_STR X86_EOL+ { (Ascii,  [Estr(s)]) }
| X86_BSS              X86_EOL+ { (Bss,    [])        }
| X86_ASCIZ  s=X86_STR X86_EOL+ { (Asciz,  [Estr(s)]) }
| X86_STRING s=X86_STR X86_EOL+ { (String, [Estr(s)]) }
| X86_SPACE  i=X86_INT X86_EOL+ { (Space,  [Eint(i)]) }
| X86_LONG   i=X86_INT X86_EOL+ { (Long,   [Eint(i)]) }
| X86_ZERO   i=X86_INT X86_EOL+ { (Zero,   [Eint(i)]) }
| X86_GLOBL  l=label   X86_EOL+ { (Globl,  [Elab(l)]) }
| l=X86_UNKNWN el=separated_list(COMMA, dir_expr) X86_EOL+
                                { (Unknown l, el)     }

dir_expr:
| s=X86_STR  { Estr s }
| i=X86_INT  { Eint i }
| l=label    { Elab l }

text_instruction:
| t=text_instruction_desc       { mk_text_instr t $loc }

text_instruction_desc:
| text_ops         X86_EOL+ { Tinstr  $1                        }
| X86_JMP    label X86_EOL+ { Tjump   $2                        }
| X86_BRANCH label X86_EOL+ { Tbranch (string_to_cc $1, $2)     }
| label COLON      X86_EOL* { Tlabel  $1                        }
| X86_LLAB         X86_EOL* { Tlabel ($1, Loc.extract $loc, []) }
| X86_ASSERT       X86_EOL* { Tlogic (Asm_model.Lassert    $1)  }
| X86_INVARIANT    X86_EOL* { Tlogic (Asm_model.Linvariant $1)  }
| X86_ASSUME       X86_EOL* { Tlogic (Asm_model.Lassume    $1)  }
| X86_HAVOC        X86_EOL* { Tlogic (Asm_model.Lhavoc     $1)  }
| directives                { Tdir    $1                        }


text_ops:
(* no operands *)
| X86_CLTD                    { Cltd }
| X86_CQTO                    { Cqto }
| X86_RET                     { Ret  }
(* 1 operand *)
| X86_CALL label          { Call $2     }
| X86_NEG  d              { Neg ($1, $2) }
| X86_INC  d              { Inc ($1, $2) }
| X86_DEC  d              { Dec ($1, $2) }
| X86_NOT  d              { Not ($1, $2) }
| X86_IDIV d              { Idiv($1, $2) }
| X86_DIV  d              { Div ($1, $2) }
| X86_PUSH s              { Push($1, $2) }
| X86_POP  d              { Pop ($1, $2) }
| X86_IMUL d              { Imul($1, $2, None, None) }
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
| i=X86_ANDN o1=r   COMMA o2=r COMMA o3=r { Andn  (i, o1, o2, o3) }
| i=X86_IMUL o1=imm COMMA o2=d COMMA o3=r { Imul(i, o1, Some o2, Some o3) }

attribute:
| ATTRIBUTE { Ptree.ATstr (Ident.create_attribute $1) }

label:
| l=X86_LAB a=attribute*
  { l, Loc.extract $loc, a }

(* Valeur memoire *)

s:
| imm       { $1 }
| X86_REG   { Oreg $1 }
| m         { $1 }

d:
| m         { $1 }
| X86_REG   { Oreg $1 }

r:
| X86_REG   { Oreg $1 }

imm:
| X86_DOL imm_val { Oimm $2 }

imm_val:
| l = X86_LAB a=attribute* { Ilab (l, Loc.extract $loc, a) }
| i = X86_INT { Iint i }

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
