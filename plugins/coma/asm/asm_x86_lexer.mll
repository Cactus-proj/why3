{
  open Why3
  open Lexing
  open Asm_x86_parser
  open Asm_x86_error

  let string_buffer = Buffer.create 1024

  let assertion_buffer = Buffer.create 1024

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


  let letter_to_size l loc =
    match l with
        None      -> 0
      | Some (s)  ->
        match s with
          'b'     -> 8
        | 'w'     -> 16
        | 'l'     -> 32
        | 'q'     -> 64
        | 's'     -> 32
        | 'd'     -> 64
        | _ as c  -> unknown_size loc (Printf.sprintf "%c" c)

  let string_to_size l =
    match l with
        None       -> (0,0)
      | Some (s)   ->
        match s with
          "bw"     -> ( 8,16)
        | "bl"     -> ( 8,32)
        | "bq"     -> ( 8,64)
        | "wl"     -> (16,32)
        | "wq"     -> (16,64)
        | "lq"     -> (32,64)
        | _        -> assert false

  let local_symbol_counter=
    Array.make 10 0

  let inc_cell sn =
      let n = char_to_int sn in
      local_symbol_counter.(n) <- local_symbol_counter.(n) + 1

  let get_cell sn =
      let n = char_to_int sn in
      local_symbol_counter.(n)

  let transform_local_name n forward line=
      if forward then
          Printf.sprintf "%c%c%d" n '\001' ((get_cell n) + 1)
      else
          let num = get_cell n in
          if num <> 0 then
              Printf.sprintf "%c%c%d" n '\001' num
          else
              undefined_back_ref line n

  let assertion_to_token asst log =
    match asst with
    | "assume"   -> X86_ASSUME     log
    | "invariant" -> X86_INVARIANT log
    | "assert"    -> X86_ASSERT    log
    | _           -> assert false

}


(* Alphanumeric *)
let space  = [' ' '\t']*
let digit  = ['0'-'9']
let lower  = ['a'-'z']
let upper  = ['A'-'Z']
let letter = lower  | upper
let lud    = letter | digit
let label  = ('.'|'_'|letter) ('$'|letter| digit | '_')*


(* Numbers *)
let bin = ['0' '1']
let hex = ['a'-'f' 'A'-'F']

let binnum = '0'['b' 'B'](bin)*
let octnum = '0'['0'-'7']*
let decnum = ['1'-'9']digit*
let hexnum = '0' ['x' 'X'](digit | hex)*

let integer = ('-')?(binnum | octnum | decnum | hexnum )

(* Data length *)
let length = "b" | "w" | "l" | "q"
let special_length = "bw" | "bl" | "bq"
                          | "wl" | "wq"


(* Conditions codes *)

let cc = "e" | "ne" | "s" | "ns"
       | "g" | "ge" | "l" | "le"
       | "a" | "ae" | "b" | "be"

(* Registers *)
let register64name =  "rax" | "rbx" | "rcx" | "rdx"
                    | "rsi" | "rdi" | "rbp" | "rsp"
                    | "r8"  | "r9"  | "r10" | "r11"
                    | "r12" | "r13" | "r14" | "r15"

let register32name =  "eax"  | "ebx"  | "ecx"  | "edx"
                    | "esi"  | "edi"  | "ebp"  | "esp"
                    | "r8d"  | "r9d"  | "r10d" | "r11d"
                    | "r12d" | "r13d" | "r14d" | "r15d"

let register16name =  "ax"   | "bx"   | "cx"   | "dx"
                    | "si"   | "di"   | "bp"   | "sp"
                    | "r8w"  | "r9w"  | "r10w" | "r11w"
                    | "r12w" | "r13w" | "r14w" | "r15w"

let register8name =  "ah"   | "al"   | "bh"   | "bl"
                   | "ch"   | "cl"   | "dh"   | "dl"
                   | "sil"  | "dil"  | "bpl"  | "spl"
                   | "r8b"  | "r9b"  | "r10b" | "r11b"
                   | "r12b" | "r13b" | "r14b" | "r15b"

let floatregister =  "xmm0"  | "xmm1"  | "xmm2"  | "xmm3"
                   | "xmm4"  | "xmm5"  | "xmm6"  | "xmm7"
                   | "xmm8"  | "xmm9"  | "xmm10" | "xmm11"
                   | "xmm12" | "xmm13" | "xmm14" | "xmm15"

let assrt = "assert" | "assume" | "invariant"

let unsuported_directives=
  ".abort"   | ".ABORT"  | ".align"  | ".app-file" |
  ".balign"  | ".byte"   | ".comm"   | ".def"      |
  ".desc"    | ".dim"    | ".double" | ".eject"    |
  ".else"    | ".endef"  | ".endif"  | ".equ"      |
  ".equiv"   | ".err"    | ".extern" | ".file"     |
  ".fill"    | ".float"  | ".hword"  | ".ident"    |
  ".if"      | ".include"| ".int"    | ".irp"      |
  ".irpc"    | ".lcomm"  | ".lflags" | ".line"     |
  ".linkonce"| ".ln"     | ".list"   | ".macro"    |
  ".mri"     | ".nolist" | ".octa"   | ".org"      |
  ".p2align" | ".psize"  | ".quad"   | ".rept"     |
  ".sbttl"   | ".scl"    | ".section"| ".set"      |
  ".short"   | ".single" | ".size"   | ".sleb128"  |
  ".skip"    | ".stabd"  | ".stabn"  | ".stabs"    |
  ".symver"  | ".tag"    | ".title"  | ".type"     |
  ".uleb128" | ".val"    | ".word"

let use_regex = lower+ ('.' lower lud*)* ('.' upper lud*)
(* Assembly *)

rule token = parse
  | '\n'    { new_line lexbuf; X86_EOL }
  | space*  { token lexbuf }
(*
  | '*'  { X86_EMUL }
  | '/'  { X86_EDIV }
  | '%'  { X86_EREM }
  | '<'
  | "<<" { X86_ESL }
  | '>'
  | ">>" { X86_ESR }
  | '|'  { X86_EOR }
  | '&'  { X86_EAND }
  | '^'  { X86_EXOR }
  | '!'  { X86_ENOR }
  | '+'  { X86_EADD }
  | '-'  { X86_ESUB }
  | '~'  { X86_ENOT }
*)
  | ',' { COMMA }
  | '(' { LEFTPAR }
  | ')' { RIGHTPAR }
  | ':' { COLON }
  | '$' { X86_DOL }

  | ".text"              { X86_TEXT }
  | ".data"              { X86_DATA }
  | ".ascii"             { X86_ASCII }
  | ".asciz"             { X86_ASCIZ }
  | ".zero"              { X86_ZERO }
  | ".bss"               { X86_BSS }
  | ".string"            { X86_STRING }
  | ".long"              { X86_LONG }
  | ".space"             { X86_SPACE }
  | ".global" | ".globl" { X86_GLOBL }
  | unsuported_directives as ud
                         { X86_UNKNWN ud }
  (* Branch and Jump*)
  | "jmp"                { X86_JMP }
  | "j"(cc as cond)      { X86_BRANCH(cond) }

  (* Comparisons *)
  | "cmp" (length as l)?
    { X86_CMP (letter_to_size l (lexeme_start_p lexbuf).pos_lnum) }
  | "test" (length as l)?
    { X86_TEST (letter_to_size l (lexeme_start_p lexbuf).pos_lnum) }

  (* Logic ops *)
  | "not" (length as l)?
    { X86_NOT ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "and" (length as l)?
    { X86_AND ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "or"  (length as l)?
    { X86_OR ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "xor" (length as l)?
    { X86_XOR ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }

  (* Shift ops *)
  | "sal" (length as l)?
    { X86_SAL ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "sar" (length as l)?
    { X86_SAR ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "shr" (length as l)?
    { X86_SHR ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }

  (* Arithmetic ops *)
  | "add" (length as l)?
    { X86_ADD ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "sub" (length as l)?
    { X86_SUB ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "inc" (length as l)?
    { X86_INC ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "dec" (length as l)?
    { X86_DEC ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "neg" (length as l)?
    { X86_NEG ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "imul" (("w" | "l" | "q") as l)?
    { X86_IMUL ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "lea" (length as l)?
    { X86_LEA ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "dec" (length as l)?
    { X86_DEC ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "div" (length as l)?
    { X86_DIV ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "idiv" (length as l)?
    { X86_IDIV ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "cltd"
    { X86_CLTD }
  | "cqto"
    { X86_CQTO }

  (* Data movement *)
  | "mov"  (length as l)?
    { X86_MOV ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  | "movs" ( (special_length | "lq") as l)?
    { X86_MOVS (string_to_size l ) }
  | "movz" ( special_length as l)?
    { X86_MOVZ (string_to_size l ) }
  | "movabs" ('q' as l)?
    { X86_MOVABS ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum))}
  | "push" (['q' 'w'] as s)?
    { X86_PUSH (letter_to_size s (lexeme_start_p lexbuf).pos_lnum) }
  | "pop" (['q' 'w'] as s)?
    { X86_POP (letter_to_size s(lexeme_start_p lexbuf).pos_lnum) }

  (* Special instructions   *)
  | "call"      { X86_CALL }
  | "ret"       { X86_RET }

  | '%'(register64name as r)
    { X86_REG(Asm_x86_syntax.{register_name = r; register_size = 64})}
  | '%'(register32name as r)
    { X86_REG(Asm_x86_syntax.{register_name = r; register_size = 32})}
  | '%'(register16name as r)
    { X86_REG(Asm_x86_syntax.{register_name = r; register_size = 16})}
  | '%'(register8name as r)
    { X86_REG(Asm_x86_syntax.{register_name = r; register_size = 8})}

  | integer as i                    { X86_INT (int_of_string i) }
  | label as l                      { X86_LAB l }
  | (digit as l) ':'                {inc_cell l; X86_LLAB (transform_local_name l false (lexeme_start_p lexbuf).pos_lnum) }
  | (digit as n) (['f' 'b'] as fwd) { X86_LAB (transform_local_name n (fwd = 'f') (lexeme_start_p lexbuf).pos_lnum) }
  | '\"'                            { X86_STR(str lexbuf) }

  (* ASSERTION FOR WHY3 *)
  | "#@ use " (use_regex as u) space '\n' { new_line lexbuf; X86_USE u }
  | "#@"space (assrt as as_type)  space ([^'\n']* as s) space '\n'
    { new_line lexbuf; assertion_to_token as_type s }
  | "/*@" space (assrt as as_type) space
    { let s = multiple_assertion lexbuf in assertion_to_token as_type s }

  | '#' [^'\n']* '\n' { new_line lexbuf; X86_EOL }
  | "/*"              { comment lexbuf; token lexbuf } 

  | eof     { EOF }
  |  _ as c { unknown_char (lexeme_start_p lexbuf).pos_lnum c }

and comment = parse
  | "*/"  {}
  | '\n'  { new_line lexbuf; comment lexbuf }
  | eof   { unclosed_comment (lexeme_start_p lexbuf).pos_lnum }
  | _     { comment lexbuf }

and str = parse
  | '"'             { let s = Buffer.contents string_buffer in
                      Buffer.reset string_buffer;
                      s }
  | "\\n"           { Buffer.add_char string_buffer '\n';
                      str lexbuf }
  | "\\t"           { Buffer.add_char string_buffer '\t';
                      str lexbuf }
  | "\\\""          { Buffer.add_char string_buffer '"';
                      str lexbuf }
  | "\\\\"          { Buffer.add_char string_buffer '\\';
                      str lexbuf }
  | "\\" (_ as c)   { illegal_escape_char (lexeme_start_p lexbuf).pos_lnum c }
  | '\n'            { unclosed_string (lexeme_start_p lexbuf).pos_lnum }
  | _ as c          { Buffer.add_char string_buffer c;
                      str lexbuf }
  | eof             { unclosed_string (lexeme_start_p lexbuf).pos_lnum }

and multiple_assertion = parse
  | "*/"
    { let s = Buffer.contents assertion_buffer in
      Buffer.reset assertion_buffer; s }
  | '\n'
    { Buffer.add_char assertion_buffer '\n'; new_line lexbuf;
      multiple_assertion lexbuf }
  | eof
    { unclosed_assertions (lexeme_start_p lexbuf).pos_lnum }
  | _ as c
    { Buffer.add_char assertion_buffer c; multiple_assertion lexbuf }


{

  let () = Exn_printer.register (fun fmt exn -> match exn with
  | Asm_x86_parser.Error ->
      Loc.errorm "Syntax error in x86 file: TODO add loc"
  | _ -> raise exn)

  let parse_channel file c =
    let lb = Lexing.from_channel c in
    Loc.set_file file lb;
    try
      Asm_x86_parser.file token lb
    with
      Asm_x86_parser.Error as e ->
      raise (Loc.Located
               (Loc.extract (lb.Lexing.lex_start_p, lb.Lexing.lex_curr_p),e))
}
