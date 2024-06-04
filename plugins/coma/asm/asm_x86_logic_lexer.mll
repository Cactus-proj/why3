{
  open Why3
  open Lexing
  open Asm_x86_logic_parser

}

(* Alphanumeric *)
let space  = [' ' '\t']*
let digit  = ['0'-'9']
let lower  = ['a'-'z']
let upper  = ['A'-'Z']
let letter = lower  | upper
let lud    = letter | digit
let label  = ('.'|'_'|letter) ('$'|letter| digit | '_')*

let bin = ['0' '1']
let hex = ['a'-'f' 'A'-'F']

let binnum = '0'['b' 'B'](bin)*
let octnum = '0'['0'-'7']*
let decnum = ['1'-'9']digit*
let hexnum = '0' ['x' 'X'](digit | hex)*

let integer = ('-')?(binnum | octnum | decnum | hexnum )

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

rule token = parse
  | '\n'    { new_line lexbuf; token lexbuf }
  | space*  { token lexbuf }
  | '(' { LEFTPAR }
  | ')' { RIGHTPAR }
  (* | '$' { X86_DOL } *)

  (* | '%'(register64name as r)
    { X86_REG(Asm_x86_syntax.{register_name = r; register_size = 64})}
  | '%'(register32name as r)
    { X86_REG(Asm_x86_syntax.{register_name = r; register_size = 32})}
  | '%'(register16name as r)
    { X86_REG(Asm_x86_syntax.{register_name = r; register_size = 16})}
  | '%'(register8name as r)
    { X86_REG(Asm_x86_syntax.{register_name = r; register_size = 8})} *)

  | integer as i
    { INT (int_of_string i) }

  | eof     { EOF }
  |  _ as c { failwith "TODO" }

{

  let () = Exn_printer.register (fun fmt exn -> match exn with
  | Asm_x86_logic_parser.Error ->
      Loc.errorm "Syntax error in x86 logic proposition: TODO add loc"
  | _ -> raise exn)

  let parse_channel file c =
    let lb = Lexing.from_channel c in
    Loc.set_file file lb;
    try
      Asm_x86_logic_parser.main token lb
    with
      Asm_x86_logic_parser.Error as e ->
      raise (Loc.Located
               (Loc.extract (lb.Lexing.lex_start_p, lb.Lexing.lex_curr_p),e))
}
