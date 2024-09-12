{
  open Why3
  open Lexing
  open Asm_x86_logic_parser
  open Asm_x86_logic_syntax
  open Asm_x86_error

  let letter_to_size = function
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

let binnum = '0'['b' 'B'](bin)+
let octnum = '0'['0'-'7']*
let decnum = ['1'-'9']digit*
let hexnum = '0' ['x' 'X'](digit | hex)+

let integer = ('-')?(binnum | decnum | hexnum )

let reg64 = "rax" | "rbx" | "rcx" | "rdx"
          | "rsi" | "rdi" | "rbp" | "rsp"
          | "r8"  | "r9"  | "r10" | "r11"
          | "r12" | "r13" | "r14" | "r15"

let reg64_z = "rax0" | "rbx0" | "rcx0" | "rdx0"
            | "rsi0" | "rdi0" | "rbp0" | "rsp0"
            | "r80"  | "r90"  | "r100" | "r110"
            | "r120" | "r130" | "r140" | "r150"

let reg32 = "eax"  | "ebx"  | "ecx"  | "edx"
          | "esi"  | "edi"  | "ebp"  | "esp"
          | "r8d"  | "r9d"  | "r10d" | "r11d"
          | "r12d" | "r13d" | "r14d" | "r15d"

let reg16 = "ax"   | "bx"   | "cx"   | "dx"
          | "si"   | "di"   | "bp"   | "sp"
          | "r8w"  | "r9w"  | "r10w" | "r11w"
          | "r12w" | "r13w" | "r14w" | "r15w"

let reg8_l = "al"   | "bl"   | "cl"   | "dl"
           | "sil"  | "dil"  | "bpl"  | "spl"
           | "r8b"  | "r9b"  | "r10b" | "r11b"
           | "r12b" | "r13b" | "r14b" | "r15b"

let reg8_h = "ah" | "bh" | "ch" | "dh"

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
  | "[63:]" | "[63:0]"     { BV All }
  | "[31:]" | "[31:0]"     { BV Half }
  | "[15:]" | "[15:0]"     { BV Quarter }
  | "[7:]"  | "[7:0]"      { BV Lo }
  | "[15:8]"               { BV Hi }
  | "[u]"                  { U }

  | '@' | "at"                       { AT }

  | reg64_z  as r { REG { reg_name = r; reg_type = Rint All } }
  | reg64  as r   { REG { reg_name = r; reg_type = Rint All } }
  | reg32  as r   { REG { reg_name = r; reg_type = Rint Half } }
  | reg16  as r   { REG { reg_name = r; reg_type = Rint Quarter } }
  | reg8_l as r   { REG { reg_name = r; reg_type = Rint Lo } }
  | reg8_h as r   { REG { reg_name = r; reg_type = Rint Hi } }

  | ident   as i   { IDENT i }
  | integer as i   { INT (int_of_string i) }
  | ('-'? octnum) as i  { INT (int_of_string ("0o" ^ i)) }

  (* literal constant BV *)
  | '#' integer    { failwith "TODO" }

  | eof     { EOF }
  |  _ as c { raise (Lexing_error (Printf.sprintf "Error unknown character %C" c)) }

{
  let parse_reglist file lb =
    Loc.set_file file lb;
    Why3.Loc.with_location (Asm_x86_logic_parser.reglist token) lb

  let parse_channel file lb =
    Loc.set_file file lb;
    Why3.Loc.with_location (Asm_x86_logic_parser.main token) lb
}
