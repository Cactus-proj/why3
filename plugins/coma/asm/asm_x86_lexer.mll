{
  open Lexing
  open Asm_x86_parser
  open Asm_x86_error
  open Asm_x86_parser

  let string_buffer = Buffer.create 1024

  let assertion_buffer = Buffer.create 1024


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

  let string_to_size l loc =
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
}     


(* Alphanumeric *)
let space = [' ' '\t']*
let digit = ['0'-'9']*
let letter = ['a'-'z' 'A'-'Z']
let ident = letter (digit|letter)*
let label = '.' ? (ident | '_')+


(* Numbers *)
let bin = ['0' '1']
(* let oct = ['2'-'7'] *)
let dec = ['2'-'9']
let hex = ['a'-'f' 'A'-'F']

let binnum = '0'['b' 'B'] (bin)*
(* let octnum = '0'['o' 'O'] (bin | oct)* *)
let decnum = (bin | dec)*
let hexnum = '0' ['x' 'X'](bin | dec | hex)*

let integer = ('-')?(binnum | decnum | hexnum )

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

let assrt = "assert"

(* Assembly *)

rule token = parse
  | '\n'    { new_line lexbuf; EOL }
  | space*  { token lexbuf }

  | ',' { COMMA }
  | '(' { LPAR }
  | ')' { RPAR }
  | ':' { COLON }

  | '#' [^'\n']* '\n' { new_line lexbuf;EOL }
  | "/*"              { comment lexbuf; token lexbuf }
  

  | ".text"              { TEXT }
  | ".data"              { DATA }
  | ".ascii"             { ASCII }
  | ".asciz"             { ASCIZ }
  | ".zero"              { ZERO }
  | ".bss"               { BSS }
  | ".string"            { STRING }
  | ".long"              { LONG }
  | ".space"             { SPACE }
  | ".global" | ".globl" { GLOBL }

  (* Branch and Jump*)
  | "jmp"                { BRANCH }
  | "j"(cc as cond)      { JMP(cond) }

  (* Comparisons *)
  |"cmp" (length as l)?
    { CMP (letter_to_size l (lexeme_start_p lexbuf).pos_lnum) }
  |"test" (length as l)?
    { TEST (letter_to_size l (lexeme_start_p lexbuf).pos_lnum) }

  (* Logic ops *)
  |"not" (length as l)?
    { NOT ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"and" (length as l)?
    { AND ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"or"  (length as l)?
    { OR ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"xor" (length as l)?
    { XOR ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }

  (* Shift ops *)
  |"sal" (length as l)?
    { SAL ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"sar" (length as l)?
    { SAR ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"shr" (length as l)?
    { SHR ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  
  (* Arithmetic ops *)
  |"add" (length as l)?
    { ADD ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"sub" (length as l)?                 
    { SUB ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"inc" (length as l)?
    { INC ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"dec" (length as l)?
    { DEC ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"neg" (length as l)?
    { NEG ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"imul" (("w" | "l" | "q") as l)?     
    { IMUL ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"lea" (length as l)?
    { LEA ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"dec" (length as l)?
    { DEC ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"idivl"
    { IDIVL }
  |"divl"
    { DIVL }
  |"cltd"
    { CLTD }
  |"idivq"
    { IDIVQ }
  |"divq"
    { DIVQ }
  |"cqto"
    { CQTO }

  (* Data movement *)
  |"mov"  (length as l)?
    { MOV ((letter_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"movs" ( (special_length | "lq") as l)? 
    { MOVS ((string_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"movz" ( special_length as l)?
    { MOVZ ((string_to_size l (lexeme_start_p lexbuf).pos_lnum)) }
  |"movabsq"
    { MOVABSQ } 
  |"pushq"
    { PUSH }
  |"popq" 
    { POP }

  (* Special instructions   *)
  |"call"      { CALL }
  |"ret"       { RET }
  |"leave"     { LEAVE }
  |"enter"     { ENTER }
  
  |"$"         { DOL }

  |'%'(register64name as r) 
    { REG({register_name = r; register_size = 64})} 
  |'%'(register32name as r) 
    { REG({register_name = r; register_size = 32})} 
  |'%'(register16name as r) 
    { REG({register_name = r; register_size = 16})} 
  |'%'(register8name as r) 
    { REG({register_name = r; register_size = 8})} 
    
  | integer as i         { INT (int_of_string i) }
  | label as l           { LAB l }
  | '\"'                      { STR(str lexbuf) }

  (* ASSERTION FOR WHY3 *)
  |"#@"space assrt space ([^'\n']* as ass) space '\n'
    {new_line lexbuf; ASSERTION ass}
  |"#@"space assrt space ([^'\n']* as ass) space eof
    {ASSERTION ass}
  |"/*@"
    {let s = multiple_assertion lexbuf in ASSERTION s}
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
  | "@/"  
    {let s = Buffer.contents assertion_buffer in
     Buffer.reset assertion_buffer; s}
  | '\n'  
    {Buffer.add_char assertion_buffer '\n'; new_line lexbuf; 
     multiple_assertion lexbuf}
  | eof   
    { unclosed_assertions (lexeme_start_p lexbuf).pos_lnum }
  | _ as c
    {Buffer.add_char assertion_buffer c; multiple_assertion lexbuf }
