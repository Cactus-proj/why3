{
  open Why3
  open Lexing
  open Asm_x86_logic_parser

  let letter_to_size l =
    match l with
    | 'q' -> 64
    | 'l' -> 32
    | 'w' -> 16
    | 'b' -> 8
    | _   -> assert false
}

(* Alphanumeric *)
let space  = [' ' '\t']*
let digit  = ['0'-'9']
let lower  = ['a'-'z']
let upper  = ['A'-'Z']
let letter = lower  | upper
let lud    = letter | digit
let ident  = ('_' | lower) ('_' | lud)*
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

let register8name_l = "al"   | "bl"   | "cl"   | "dl"
                    | "sil"  | "dil"  | "bpl"  | "spl"
                    | "r8b"  | "r9b"  | "r10b" | "r11b"
                    | "r12b" | "r13b" | "r14b" | "r15b"

let register8name_h = "ah" | "bh" | "ch" | "dh"

let size = ['b' 'w' 'l' 'q']

rule token = parse
  | '\n'    { new_line lexbuf; token lexbuf }
  | space*  { token lexbuf }
  | '('                    { LEFTPAR  }
  | ')'                    { RIGHTPAR }
  | '.'                    { DOT      }
  | '['                    { LBRACK   }
  | ']'                    { RBRACK   }
  | "="                    { EQ    }
  | "<>"                   { NE    }
  | "<"                    { LT    }
  | ">"                    { GT    }
  | "<="                   { LE    }
  | ">="                   { GE    }
  | "not"                  { NOT   }
  | "\\/"                  { OR    }
  | "/\\"                  { AND   }
  | "&&"                   { AAND  }
  | "||"                   { AOR   }
  | "->"                   { IMP   }
  | "<->"                  { IFF   }
  | "+"                    { ADD   }
  | "-"                    { SUB   }
  | "*"                    { MUL   }
  | "/"                    { DIV   }
  | "%"                    { MOD   }
  | "~"                    { NEG   }

  | "true"                 { TRUE  }
  | "false"                { FALSE }
  | "if"                   { IF    }
  | "then"                 { THEN  }
  | "else"                 { ELSE  }
  | "let"                  { LET   }
  | "in"                   { IN    }
  | "forall"               { FORALL }
  | "exists"               { EXISTS }
  | "mem"                  { MEM }
  | size as s              { SIZE (letter_to_size s) }

  | "[:]"
  | "[64:]" | "[64:0]"     { BV All }
  | "[32:]" | "[32:0]"     { BV Half }
  | "[16:]" | "[16:0]"     { BV Quarter }
  | "[8:]"  | "[8:0]"      { BV Lo }
  | "[16:8]"               { BV Hi }
  | "[u]"                  { U }


  | '@' | "at"                       { AT }
  | "label" space+ ([^ '\n']* as s)  { LABEL s }


  | register64name  as r   { REG { reg_name = r; reg_type = Rint All } }
  | register32name  as r   { REG { reg_name = r; reg_type = Rint Half } }
  | register16name  as r   { REG { reg_name = r; reg_type = Rint Quarter } }
  | register8name_l as r   { REG { reg_name = r; reg_type = Rint Lo } }
  | register8name_h as r   { REG { reg_name = r; reg_type = Rint Hi } }

  | ident   as i   { IDENT i }
  | integer as i   { INT (int_of_string i) }

  | eof            { EOF }
  |  _ as c        { failwith (Format.sprintf "TODO: not reco char %c" c) }

{
  let () = Exn_printer.register (fun fmt exn -> match exn with
  | Asm_x86_logic_parser.Error ->
      Loc.errorm "Syntax error in x86 logic proposition: TODO add loc"
  | _ -> raise exn)

  let parse_channel file lb =
    Loc.set_file file lb;
    try
      Asm_x86_logic_parser.main token lb
    with
      Asm_x86_logic_parser.Error as e ->
      raise (Loc.Located
               (Loc.extract (lb.Lexing.lex_start_p, lb.Lexing.lex_curr_p),e))

  let parse_reglist file lb =
    Loc.set_file file lb;
    try
      Asm_x86_logic_parser.reglist token lb
    with
      Asm_x86_logic_parser.Error as e ->
      raise (Loc.Located
               (Loc.extract (lb.Lexing.lex_start_p, lb.Lexing.lex_curr_p),e))
}
