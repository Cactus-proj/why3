(********************************************************************)
(*                                                                  *)
(*  The Why3 Verification Platform   /   The Why3 Development Team  *)
(*  Copyright 2010-2025 --  Inria - CNRS - Paris-Saclay University  *)
(*                                                                  *)
(*  This software is distributed under the terms of the GNU Lesser  *)
(*  General Public License version 2.1, with the special exception  *)
(*  on linking described in file LICENSE.                           *)
(*                                                                  *)
(********************************************************************)

{
  open Lexing
  open Why3
  open Wstdlib
  open Cm_parser

  let keywords = Hstr.create 97

  let () = List.iter (fun (x,y) -> Hstr.add keywords x y) [
    "and", AND;
    "as", AS;
    "do", DO;
    "else", ELSE;
    "end", END;
    "ensures", ENSURES;
    "false", FALSE;
    "fun", FUN;
    "if", IF;
    "in", IN;
    "let", LET;
    "module", MODULE;
    "not", NOT;
    "out", OUT;
    "rec", REC;
    "requires", REQUIRES;
    "return", RETURN;
    "true", TRUE;
    "try", TRY;
    "when", WHEN;
    "where", WHERE;
    "while", WHILE;
    "with", WITH;
(*
    "alias", ALIAS;
    "any", ANY;
    "assert", ASSERT;
    "assume", ASSUME;
    "at", AT;
    "axiom", AXIOM;
    "begin", BEGIN;
    "break", BREAK;
    "by", BY;
    "check", CHECK;
    "clone", CLONE;
    "coinductive", COINDUCTIVE;
    "constant", CONSTANT;
    "continue", CONTINUE;
    "diverges", DIVERGES;
    "done", DONE;
    "downto", DOWNTO;
    "epsilon", EPSILON;
    "exception", EXCEPTION;
    "exists", EXISTS;
    "export", EXPORT;
    "float", FLOAT; (* contextual *)
    "for", FOR;
    "forall", FORALL;
    "function", FUNCTION;
    "ghost", GHOST;
    "goal", GOAL;
    "import", IMPORT;
    "inductive", INDUCTIVE;
    "invariant", INVARIANT;
    "label", LABEL;
    "lemma", LEMMA;
    "match", MATCH;
    "meta", META;
    "mutable", MUTABLE;
    "old", OLD;
    "partial", PARTIAL;
    "predicate", PREDICATE;
    "private", PRIVATE;
    "pure", PURE;
    "raise", RAISE;
    "raises", RAISES;
    "range", RANGE; (* contextual *)
    "reads", READS;
    "ref", REF; (* contextual *)
    "returns", RETURNS;
    "scope", SCOPE;
    "so", SO;
    "then", THEN;
    "theory", THEORY;
    "to", TO;
    "type", TYPE;
    "use", USE;
    "val", VAL;
    "variant", VARIANT;
    "writes", WRITES;
*)
  ]

  let span_alias = Hstr.create 16
(*   let attr_alias = Hstr.create 16 *)

  let resolve_file lb fn = Lexlib.resolve_file lb.lex_curr_p.pos_fname fn

}

let space = [' ' '\t' '\r']
let quote = '\''

let bin = ['0' '1']
let oct = ['0'-'7']
let dec = ['0'-'9']
let hex = ['0'-'9' 'a'-'f' 'A'-'F']

let bin_sep = ['0' '1' '_']
let oct_sep = ['0'-'7' '_']
let dec_sep = ['0'-'9' '_']
let hex_sep = ['0'-'9' 'a'-'f' 'A'-'F' '_']

let lalpha = ['a'-'z']
let ualpha = ['A'-'Z']
let alpha  = ['a'-'z' 'A'-'Z']

let suffix = (alpha | quote* dec_sep)* quote*
let lident = ['a'-'z' '_'] suffix
let uident = ['A'-'Z'] suffix

let core_suffix = quote alpha suffix
let core_lident = lident core_suffix+
let core_uident = uident core_suffix+

let op_char_0 = ['!' '?']
let op_char_1 = ['!' '$' '&' '?' '@' '^' '.' ':' '|' '#']
let op_char_2 = ['*' '/' '\\' '%']
let op_char_3 = ['+' '-']
let op_char_4 = ['=' '<' '>' '~']
let op_char_12 = op_char_1 | op_char_2
let op_char_123 = op_char_12 | op_char_3
let op_char_1234 = op_char_123 | op_char_4

let attr_char = ['\033'-'\090' '\094'-'\126']

rule token = parse
  | "[##" space* ("\"" ([^ '\010' '\013' '"' ]* as file) "\"" space*)?
    (dec+ as line) space* (dec+ as char) space* "]"
      { let file = Option.map (resolve_file lexbuf) file in
        Lexlib.update_loc lexbuf file (int_of_string line) (int_of_string char);
        token lexbuf }
  | "[#" space* "\"" ([^ '\010' '\013' '"' ]* as file) "\"" space*
    (dec+ as bline) space* (dec+ as bchar) space*
    (dec+ as eline) space* (dec+ as echar) space* "]"
      { let file = resolve_file lexbuf file in
        POSITION (Loc.user_position file
                    (int_of_string bline) (int_of_string bchar)
                    (int_of_string eline) (int_of_string echar)) }
  | "[#=" space* (lident as lid) space*
    "\"" ([^ '\010' '\013' '"' ]* as file) "\"" space*
    (dec+ as bline) space* (dec+ as bchar) space*
    (dec+ as eline) space* (dec+ as echar) space* "]"
      { let file = resolve_file lexbuf file in
        let pos = Loc.user_position file
                    (int_of_string bline) (int_of_string bchar)
                    (int_of_string eline) (int_of_string echar) in
        Hstr.replace span_alias lid pos;
        token lexbuf }
  | "[#%" space* (lident as lid) space* "]"
      { try POSITION (Hstr.find span_alias lid)
        with Not_found -> Loc.errorm "unknown span alias" }
(*
  | "[@=" space* (lident as lid) space*
    (attr_char+ (' '+ attr_char+)* as s) space* "]"
      { Hstr.replace attr_alias lid s;
        token lexbuf }
  | "[@%" space* (lident as lid) space* "]"
      { try ATTRIBUTE (Hstr.find attr_alias lid)
        with Not_found -> Loc.errorm "unknown attribute alias" }
*)
  | "[@" space* (attr_char+ (' '+ attr_char+)* as s) space* "]"
      { ATTRIBUTE s }
  | '\n'
      { Lexing.new_line lexbuf; token lexbuf }
  | space+
      { token lexbuf }
  | eof
      { EOF }
  | _ as c
      { Lexlib.illegal_character c lexbuf }

{

  let () = Exn_printer.register (fun fmt exn -> match exn with
    | Cm_parser.Error -> Format.pp_print_string fmt "syntax error"
    | _ -> raise exn)

  let parse_channel file c =
    let lb = Lexing.from_channel c in
    Loc.set_file file lb;
    try
      Cm_parser.top_level token lb
    with
      Coma_parser.Error as e ->
      raise (Loc.Located (Loc.extract (lb.lex_start_p, lb.lex_curr_p),e))

}
