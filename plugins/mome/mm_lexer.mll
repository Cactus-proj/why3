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
  open Mm_ptree
  open Mm_parser

  let keywords = Hstr.create 97

  let () = List.iter (fun (x,y) -> Hstr.add keywords x y) [
    "and", AND;
    "any", ANY;
    "as", AS;
    "assert", ASSERT;
    "assume", ASSUME;
    "def", DEF;
    "else", ELSE;
    "end", END;
    "ensures", ENSURES;
    "exists", EXISTS;
    "expects", EXPECTS;
    "false", FALSE;
    "for", FOR;
    "forall", FORALL;
    "fun", FUN;
    "if", IF;
    "in", IN;
    "invariant", INVARIANT;
    "import", IMPORT;
    "let", LET;
    "module", MODULE;
    "not", NOT;
    "out", OUT;
    "rec", REC;
    "replies", REPLIES;
    "return", RETURN;
    "returns", RETURNS;
    "then", THEN;
    "true", TRUE;
    "try", TRY;
    "val", VAL;
    "variant", VARIANT;
    "when", WHEN;
    "where", WHERE;
    "while", WHILE;
    "with", WITH;
(*
    "abstract", ABSTRACT;
    "alias", ALIAS;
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
    "do", DO;
    "done", DONE;
    "downto", DOWNTO;
    "epsilon", EPSILON;
    "exception", EXCEPTION;
    "export", EXPORT;
    "float", FLOAT; (* contextual *)
    "for", FOR;
    "function", FUNCTION;
    "ghost", GHOST;
    "goal", GOAL;
    "inductive", INDUCTIVE;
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
    "scope", SCOPE;
    "so", SO;
    "theory", THEORY;
    "to", TO;
    "type", TYPE;
    "use", USE;
    "writes", WRITES;
*)
  ]

  let warn_bad_keyword = Loc.register_warning "bad_keywords" "Warn about obsolete keywords"

  let span_alias = Hstr.create 16

  let resolve_file lb fn = Lexlib.resolve_file lb.lex_curr_p.pos_fname fn

  let remove_usc = Lexlib.remove_underscores

  exception UnterminatedComment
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
  | "[#" space* (lident as id) space*
    "\"" ([^ '\010' '\013' '"' ]* as file) "\"" space*
    (dec+ as bline) space* (dec+ as bchar) space*
    (dec+ as eline) space* (dec+ as echar) space* "]"
      { let file = resolve_file lexbuf file in
        let pos = Loc.user_position file
                    (int_of_string bline) (int_of_string bchar)
                    (int_of_string eline) (int_of_string echar) in
        Hstr.replace span_alias id pos;
        token lexbuf }
  | "[#" space* (lident as id) space* "]"
      { try POSITION (Hstr.find span_alias id)
        with Not_found -> Loc.errorm "unknown span alias: %s" id }
(*
  | "[@#" space* (attr_char+ (' '+ attr_char+)* as s) space* "]"
      { ATTRIBUTE (" " ^ s) (* lexer-level attribute *) }
*)
  | "[@" space* (attr_char+ (' '+ attr_char+)* as s) space* "]"
      { ATTRIBUTE s }
  | '\n'
      { Lexing.new_line lexbuf; token lexbuf }
  | space+
      { token lexbuf }
  | "requires"
      { let loc = Loc.extract (lexbuf.lex_start_p, lexbuf.lex_curr_p) in
        Loc.warning warn_bad_keyword ~loc
          "The use of the `requires' keyword is discouraged, use `expects' instead.";
        EXPECTS }
  | "match"
      { let loc = Loc.extract (lexbuf.lex_start_p, lexbuf.lex_curr_p) in
        Loc.warning warn_bad_keyword ~loc
          "The use of the `match' keyword is discouraged, use `try' instead.";
        TRY }
  | lident as id
      { try Hstr.find keywords id with Not_found -> LIDENT id }
  | core_lident as id
      { CORE_LIDENT id }
  | uident as id
      { UIDENT id }
  | core_uident as id
      { CORE_UIDENT id }
  | quote (lalpha suffix as id)
      { QUOTE_LIDENT id }
  | dec dec_sep* as s
      { INTEGER (Number.(int_literal ILitDec ~neg:false (remove_usc s))) }
  | '0' ['x' 'X'] (hex hex_sep* as s)
      { INTEGER (Number.(int_literal ILitHex ~neg:false (remove_usc s))) }
  | '0' ['o' 'O'] (oct oct_sep* as s)
      { INTEGER (Number.(int_literal ILitOct ~neg:false (remove_usc s))) }
  | '0' ['b' 'B'] (bin bin_sep* as s)
      { INTEGER (Number.(int_literal ILitBin ~neg:false (remove_usc s))) }
  | (dec+ as s) ".."
      { Lexlib.backjump lexbuf 2;
        INTEGER (Number.(int_literal ILitDec ~neg:false s)) }
  | '0' ['x' 'X'] (hex+ as s) ".."
      { Lexlib.backjump lexbuf 2;
        INTEGER (Number.(int_literal ILitHex ~neg:false s)) }
  | (dec+ as i)     ("" as f)    ['e' 'E'] (['-' '+']? dec+ as e)
  | (dec+ as i) '.' (dec* as f) (['e' 'E'] (['-' '+']? dec+ as e))?
  | (dec* as i) '.' (dec+ as f) (['e' 'E'] (['-' '+']? dec+ as e))?
      { let e = Option.map Lexlib.remove_leading_plus e in
        REAL (Number.real_literal ~radix:10 ~neg:false ~int:i ~frac:f ~exp:e) }
  | '0' ['x' 'X'] (hex+ as i) ("" as f) ['p' 'P'] (['-' '+']? dec+ as e)
  | '0' ['x' 'X'] (hex+ as i) '.' (hex* as f) (['p' 'P'] (['-' '+']? dec+ as e))?
  | '0' ['x' 'X'] (hex* as i) '.' (hex+ as f) (['p' 'P'] (['-' '+']? dec+ as e))?
      { let e = Option.map Lexlib.remove_leading_plus e in
        REAL (Number.real_literal ~radix:16 ~neg:false ~int:i ~frac:f ~exp:e) }
  | "_"   { UNDERSCORE }
  | ","   { COMMA }
  | "("   { LPAR }
  | ")"   { RPAR }
  | "{"   { LCBR }
  | "}"   { RCBR }
  | ":"   { COLON }
  | ";"   { SEMI }
  | "=>"  { RDARROW }
  | "->"  { RARROW }
  | "->'" { Lexlib.backjump lexbuf 1; RARROW }
  | "<-"  { LARROW }
  | "<->" { LRARROW }
  | "&&"  { AMPAMP }
  | "||"  { BARBAR }
  | "."   { DOT }
  | ".."  { DOTDOT } (* not a RANGE since overloaded *)
  | "..+" { RANGE { rg_linc = true;  rg_rise = true;  rg_rinc = true } }
  | ".+." { RANGE { rg_linc = false; rg_rise = true;  rg_rinc = true } }
  | "+.." { RANGE { rg_linc = false; rg_rise = true;  rg_rinc = false } }
(*
  | "..+" { RANGE { rg_linc = true;  rg_rise = true;  rg_rinc = true  } }
  | "+.." { RANGE { rg_linc = false; rg_rise = true;  rg_rinc = false } } (* 11 / 13 *)
*)
  | "..-" { RANGE { rg_linc = true;  rg_rise = false; rg_rinc = true } }
  | ".-." { RANGE { rg_linc = false; rg_rise = false; rg_rinc = true } }
  | "-.." { RANGE { rg_linc = false; rg_rise = false; rg_rinc = false } }
(*
  | "..-" { RANGE { rg_linc = true;  rg_rise = false; rg_rinc = false } } (* 2 / 2 *)
  | "-.." { RANGE { rg_linc = false; rg_rise = false; rg_rinc = true  } } (* 7 / 9 *)
*)
  | "@"   { AT }
  | "&"   { AMP }
  | "|"   { BAR }
  | "="   { EQUAL }
(*
  | "~"   { TILDE }
  | "<"   { LT }
  | ">"   { GT }
*)
  | "<<"  { LTLT }
  | "<<:" { Lexlib.backjump lexbuf 1; LTLT }
  | ">>"  { GTGT }
  | "-"   { MINUS }
  | "["   { LSQB }
  | "]"   { RSQB }
  | "]" (quote+ as s)
      { RSQB_QUOTE s }
  | ")" (quote alpha suffix core_suffix* as s)
      { RPAR_QUOTE s }
  | ")" ('_' alpha suffix core_suffix* as s)
      { RPAR_USCORE s }
  | op_char_0 op_char_1* quote* as s
      { OP0 s }
  | op_char_1+ quote* as s
      { OP1 s }
  | op_char_1* op_char_2 op_char_12* quote* as s
      { OP2 s }
  | op_char_12* op_char_3 op_char_123* quote* as s
      { OP3 s }
  | op_char_123* op_char_4 op_char_1234* quote* as s
      { OP4 s }
  | "\""
      { STRING (Lexlib.string lexbuf) }
  | "--" [^ '\n' ]*
      { token lexbuf }
  | "[="
      { comment lexbuf; token lexbuf }
(*
  | "[*"
      { comment_alt lexbuf; token lexbuf }
*)
(*
  | '\xC2' '\xAC'         (* ¬ *) { Lexlib.adjust_pos lexbuf 1; NOT }
  | '\xE2' '\x86' '\x90'  (* ← *) { Lexlib.adjust_pos lexbuf 2; LARROW }
  | '\xE2' '\x86' '\x92'  (* → *) { Lexlib.adjust_pos lexbuf 2; RARROW }
  | '\xE2' '\x86' '\x94'  (* ↔ *) { Lexlib.adjust_pos lexbuf 2; LRARROW }
  | '\xE2' '\x87' '\x92'  (* ⇒ *) { Lexlib.adjust_pos lexbuf 2; RDARROW }
  | '\xE2' '\x88' '\x80'  (* ∀ *) { Lexlib.adjust_pos lexbuf 2; FORALL }
  | '\xE2' '\x88' '\x83'  (* ∃ *) { Lexlib.adjust_pos lexbuf 2; EXISTS }
  | '\xE2' '\x88' '\x92'  (* − *) { Lexlib.adjust_pos lexbuf 2; MINUS }
  | '\xE2' '\x88' '\xA7'  (* ∧ *) { Lexlib.adjust_pos lexbuf 2; AMPAMP }
  | '\xE2' '\x88' '\xA8'  (* ∨ *) { Lexlib.adjust_pos lexbuf 2; BARBAR }
  | '\xE2' '\x89' '\x94'  (* ≔ *) { Lexlib.adjust_pos lexbuf 2; EQDEF }
  | '\xE2' '\x89' '\x9C'  (* ≜ *) { Lexlib.adjust_pos lexbuf 2; EQDEF }
  | '\xE2' '\x89' '\x9D'  (* ≝ *) { Lexlib.adjust_pos lexbuf 2; EQDEF }
  | '\xE2' '\x89' '\xA4'  (* ≤ *) { Lexlib.adjust_pos lexbuf 2; OP4 "<=" }
  | '\xE2' '\x89' '\xA5'  (* ≥ *) { Lexlib.adjust_pos lexbuf 2; OP4 ">=" }
  | '\xE2' '\x89' '\xAA'  (* ≪ *) { Lexlib.adjust_pos lexbuf 2; LTLT }
  | '\xE2' '\x89' '\xAB'  (* ≫ *) { Lexlib.adjust_pos lexbuf 2; GTGT }
*)
  | eof
      { EOF }
  | _ as c
      { Lexlib.illegal_character c lexbuf }

and comment = parse
  | "=]"
      { () }
  | "[="
      { comment lexbuf; comment lexbuf }
(*
  | "*]"
      { raise UnterminatedComment }
  | "[*"
      { comment_alt lexbuf; comment lexbuf }
*)
  | '\n'
      { Lexing.new_line lexbuf; comment lexbuf }
  | eof
      { raise UnterminatedComment }
  | _ as c
      { let n = Lexlib.utf8_extra_bytes c in
        if n > 0 then Lexlib.adjust_pos lexbuf n;
        comment lexbuf }

(*
and comment_alt = parse
  | "*]"
      { () }
  | "=]"
      { raise UnterminatedComment }
  | "[*"
      { comment_alt lexbuf; comment_alt lexbuf }
  | "[="
      { comment lexbuf; comment_alt lexbuf }
  | '\n'
      { Lexing.new_line lexbuf; comment_alt lexbuf }
  | eof
      { raise UnterminatedComment }
  | _ as c
      { let n = Lexlib.utf8_extra_bytes c in
        if n > 0 then Lexlib.adjust_pos lexbuf n;
        comment_alt lexbuf }
*)

{
(*
  (*  - lexer-level tags [##...] and [@#...] are treated as whitespace
      - leading COLON becomes LEADING_COLON (can be turned off with a tag) *)
  let rec next_token lc ll lb =
    let tk = token lb in
    let ln = lb.lex_start_p.pos_lnum in
    match tk with
    | ATTRIBUTE " coma_lexer:leading_colon:on"  -> lc := true;  next_token lc ll lb
    | ATTRIBUTE " coma_lexer:leading_colon:off" -> lc := false; next_token lc ll lb
    | ATTRIBUTE s when String.get s 0 = ' '     -> Loc.errorm "unknown attribute%s" s
    | COLON when !lc && !ll <> ln               -> ll := ln;    LEADING_COLON
    | _     when        !ll <> ln               -> ll := ln;    tk
    | _                                         ->              tk
*)

  let token q u lb =
    let save tk = Queue.add (tk, lb.lex_start_p, lb.lex_curr_p) q in
    let pass tk = match tk with
      | UIDENT _ | CORE_UIDENT _ -> u := true;  tk
      | _                        -> u := false; tk in
    let take () = let tk,sp,cp = Queue.take q in
                  lb.lex_start_p <- sp; lb.lex_curr_p <- cp; pass tk in
    let rec seek c = let n = token lb in save n; match c, n with
      | DOT, (UIDENT _ | CORE_UIDENT _ | LIDENT _ | CORE_LIDENT _)
      | (UIDENT _ | CORE_UIDENT _), DOT -> seek n
      | (LIDENT _ | CORE_LIDENT _), (COLON | SEMI) -> take ()
      | _ -> ignore (Queue.take q); take () in
    try take () with Queue.Empty -> match token lb with
      | LCBR when !u -> save DOT; save LCBR; seek DOT
      | tk -> pass tk

(*
  let token lb =
    let tk = token lb in begin match tk with
      | UIDENT s -> Printf.eprintf "UI %s\n" s
      | LIDENT s -> Printf.eprintf "LI %s\n" s
      | LCBR -> Printf.eprintf "LCBR\n"
      | RCBR -> Printf.eprintf "RCBR\n"
      | DEF -> Printf.eprintf "DEF\n"
      | EOF -> Printf.eprintf "EOF\n"
      | DOT -> Printf.eprintf "DOT\n"
      | COLON -> Printf.eprintf "COLON\n"
      | SEMI -> Printf.eprintf "SEMI\n"
      | _ -> Printf.eprintf "??\n"
    end; tk
*)

  let parse_channel file c =
    let lb = Lexing.from_channel c in
    Loc.set_file file lb;
(*     let token = next_token (ref true) (ref (-1)) in *)
    let token = token (Queue.create ()) (ref false) in
    try Mm_parser.top_level token lb with
    | ( Mm_parser.Error | Loc.Message _ ) as e ->
      raise (Loc.Located (Loc.extract (lb.lex_start_p, lb.lex_curr_p),e))

  let () = Exn_printer.register (fun fmt exn -> match exn with
    | Mm_parser.Error -> Format.pp_print_string fmt "syntax error"
    | UnterminatedComment -> Format.pp_print_string fmt "unterminated comment"
    | _ -> raise exn)
}
