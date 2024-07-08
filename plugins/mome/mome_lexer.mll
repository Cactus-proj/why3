(********************************************************************)
(*                                                                  *)
(*  The Why3 Verification Platform   /   The Why3 Development Team  *)
(*  Copyright 2010-2022 --  Inria - CNRS - Paris-Saclay University  *)
(*                                                                  *)
(*  This software is distributed under the terms of the GNU Lesser  *)
(*  General Public License version 2.1, with the special exception  *)
(*  on linking described in file LICENSE.                           *)
(*                                                                  *)
(********************************************************************)

{
  open Lexing
  open Why3
  open Mome_parser

  let keywords = Hashtbl.create 97

  let () = List.iter (fun (x,y) -> Hashtbl.add keywords x y)
    [ "let",      LET;
      "endlet",   ENDLET;
      "fun",      FUN;
      "endfun",   ENDFUN;
      "rec",      REC;
      "endrec",   ENDREC;
      "in",       IN;
      "endin",    ENDIN;
      "if",       IF;
      "then",     THEN;
      "else",     ELSE;
      "endif",    ENDIF;
      "while",    WHILE;
      "do",       DO;
      "done",     DONE;
      "with",     WITH;
      "endwith",  ENDWITH;
      "where",    WHERE;
      "endwhere", ENDWHERE;
(*
      "break",    BREAK;
      "continue", CONTINUE;
      "return",   RETURN;
*)
      "true",     TRUE;
      "false",    FALSE;
      "as",       AS;
      "and",      AND;
    ]

  type lang = {
    is_opener: (token, unit) Hashtbl.t;
    (* open group *)
    is_lax: (token, unit) Hashtbl.t;
    implicit_sep: (token, token) Hashtbl.t;
    implicit_end: (token, token) Hashtbl.t;
    (* separator and closer group *)
    is_sep_end: (token, unit) Hashtbl.t;
    is_sep_for: (token * token, unit) Hashtbl.t;
    is_end_for: (token * token, unit) Hashtbl.t;
    (* fragile tokens *)
    is_fragile: (token, unit) Hashtbl.t;
  }

  let declare_box lang ?(lax = false)
        ?isep ?(seps = []) ?iend ?(ends = []) t =
    Hashtbl.replace lang.is_opener t ();
    if lax then Hashtbl.replace lang.is_lax t ()
           else Hashtbl.remove  lang.is_lax t;
    ( match isep with
      | Some s -> Hashtbl.replace lang.is_sep_end s ();
                  Hashtbl.replace lang.is_sep_for (s,t) ();
                  Hashtbl.replace lang.implicit_sep t s
      | None   -> Hashtbl.remove  lang.implicit_sep t );
    ( match iend with
      | Some s -> Hashtbl.replace lang.is_sep_end s ();
                  Hashtbl.replace lang.is_end_for (s,t) ();
                  Hashtbl.replace lang.implicit_end t s;
      | None   -> Hashtbl.remove  lang.implicit_end t );
    List.iter (fun s -> Hashtbl.replace lang.is_sep_end s ();
                        Hashtbl.replace lang.is_sep_for (s,t) ()) seps;
    List.iter (fun s -> Hashtbl.replace lang.is_sep_end s ();
                        Hashtbl.replace lang.is_end_for (s,t) ()) ends

  let declare_fragile lang s =
    Hashtbl.replace lang.is_fragile s ()

  let lang = {
    is_opener = Hashtbl.create 3;
    is_lax = Hashtbl.create 3;
    implicit_sep = Hashtbl.create 3;
    implicit_end = Hashtbl.create 3;
    is_sep_end = Hashtbl.create 3;
    is_sep_for = Hashtbl.create 3;
    is_end_for = Hashtbl.create 3;
    is_fragile = Hashtbl.create 3;
  }

  let is_opener t = Hashtbl.mem lang.is_opener t
  let is_lax t = Hashtbl.mem lang.is_lax t
  let implicit_sep t = Hashtbl.find_opt lang.implicit_sep t
  let implicit_end t = Hashtbl.find_opt lang.implicit_end t
  let is_sep_end t = Hashtbl.mem lang.is_sep_end t
  let is_sep_for t s = Hashtbl.mem lang.is_sep_for (t,s)
  let is_end_for t s = Hashtbl.mem lang.is_end_for (t,s)
  let is_fragile t = Hashtbl.mem lang.is_fragile t
  let is_alien t s = not (is_sep_for t s || is_end_for t s)

  let fail_smash = "syntax error: illegal indentation decrease"
  let fail_init  = "syntax error: orphaned terminator/separator token"

  let fail_par = "token '(' cannot be implicitly closed"
  let fail_brc = "token '{' cannot be implicitly closed"
  let fail_sqb = "token '[' cannot be implicitly closed"
  let fail_if  = "token 'if' cannot be implicitly closed"

  let () =
    declare_box lang INIT ~iend:(FAIL fail_init) ~ends:[EOF];
    declare_box lang LET ~isep:AND ~seps:[EQUAL] ~iend:ENDLET ~ends:[IN];
    declare_box lang FUN ~isep:AND ~seps:[EQUAL;COLON;BAR] ~iend:ENDFUN ~ends:[IN];
    declare_box lang REC ~isep:AND ~seps:[EQUAL;COLON;BAR] ~iend:ENDREC ~ends:[IN];
    declare_box lang EQUAL ~isep:SEMICOLON;
    declare_box lang RARROW ~isep:SEMICOLON;
    declare_box lang IN ~lax:true ~isep:SEMICOLON ~iend:ENDIN;
    declare_box lang DO ~isep:SEMICOLON ~iend:DONE;
    declare_box lang LEFTPAR ~isep:SEMICOLON ~iend:(FAIL fail_par) ~ends:[RIGHTPAR];
    declare_box lang LEFTBRC ~isep:SEMICOLON ~iend:(FAIL fail_brc) ~ends:[RIGHTBRC];
    declare_box lang LEFTSQ ~isep:SEMICOLON ~iend:(FAIL fail_sqb) ~ends:[RIGHTSQ];
    declare_box lang IF ~isep:SEMICOLON ~iend:(FAIL fail_if) ~ends:[THEN];
    declare_box lang THEN ~isep:SEMICOLON ~iend:ENDIF ~ends:[ELSE];
    declare_box lang ELSE ~lax:true ~isep:SEMICOLON ~iend:ENDIF;
    declare_box lang WHERE ~isep:AND ~seps:[EQUAL;COLON;BAR] ~iend:ENDWHERE;
    declare_box lang WITH ~isep:BAR ~seps:[RARROW] ~iend:ENDWITH;

    declare_fragile lang BAR;
    declare_fragile lang COLON;
    declare_fragile lang RARROW;
    declare_fragile lang EQUAL

  type kind = Box | Blob | Fresh

  type block = token * int * kind

  type state = {
    queue: token Queue.t;
    mutable stack: block list;
    mutable lemit: token;
    mutable ichar: char;
    mutable shift: int;
    tstop: int;
  }

  let create ts = {
    queue = Queue.create ();
    stack = [INIT, -2, Box];
    lemit = INIT;
    ichar = '?';
    shift = 0;
    tstop = ts;
  }

  let fail s = Loc.errorm "%a" Format.pp_print_text s

  let emit s = function
    | FAIL s -> fail s
    | t -> Queue.add t s.queue; s.lemit <- t

  let emit_sep s b = match implicit_sep b with
    | Some t when s.lemit <> t -> emit s t
    | _ -> ()

  let emit_end s b = match implicit_end b with
    | Some t -> emit s t
    | _ -> ()

  let pop = function
    | (b, d, k) :: st -> b, d, k, st
    | [] -> assert false

  let rec drop s n st =
    if n = 0 then st else
    let b, _, _, st = pop st in
    emit_end s b; drop s (n - 1) st

  let push t c k st =
    let _, d, q, _ = pop st in
    let d = if q = Blob then d else d + 1 in
    let c = if k = Blob then d else c in
    (t, c, k) :: st

  let blob = function Box -> fail fail_smash | _ -> Blob

  let rec smash c st =
    let b, d, k, rest = pop st in
    if d <= c then st else push b 0 (blob k) (smash c rest)

  let rec cut c n st =
    let b, d, _, st = pop st in
    if d <= c then b, d, st, n else cut c (n + 1) st

  let passive s c =
    let b, d, st, n = cut c 0 s.stack in
    if d < c || n = 0 && is_lax s.lemit then
      let st = smash c s.stack in
      if is_opener s.lemit then push s.lemit c Fresh st else st
    else (
      emit_end s s.lemit; ignore (drop s n s.stack); emit_sep s b;
      push b d Box st )

  (* n the length of the suffix starting from the last seen candidate
     m tokens between the current position and the last seen candidate *)

  let rec find_related t c m n = function
    | (_, d, _) :: _ when d <= c && n > 0 -> n - 1
    | (b, _, _) :: st when is_alien t b -> find_related t c (m + 1) n st
    | (_, d, _) :: st when c < d  -> find_related t c 0 (n + m + 1) st
    | _ -> if n > 0 then n - 1 else m

  let rec lost c n st =
    n > 0 && let _, d, _, st = pop st in
             d <= c || lost c (n - 1) st

  let active s t c =
    if not (is_sep_end t) then passive s c else
    let st = if is_opener s.lemit then
      push s.lemit 0 Blob s.stack else s.stack in
    let n = find_related t c 0 0 st in
    if is_fragile t && lost c n st then passive s c else
    let b, d, k, st = pop (drop s n st) in
    if is_end_for t b then smash c st else
    push b d (if d <= c then k else blob k) (smash c st)

  let add s lb ?(shift=0) t =
    let pos = lexeme_start_p lb in
    let col = pos.pos_cnum - pos.pos_bol in
    let col = col + s.shift + shift in
    s.stack <- active s t (2 * col);
    emit s t

  let new_line s lb = s.shift <- 0; new_line lb

  let new_tabs s lb tb =
    let n = String.length tb in
    let pos = lexeme_start_p lb in
    let col = pos.pos_cnum - pos.pos_bol + s.shift in
    s.shift <- s.shift + n * s.tstop - n - col mod s.tstop

  exception IllegalEscapeChar
  exception IllegalCharInString
  exception UnterminatedString
  exception UnterminatedComment

  let () = Exn_printer.register (fun fmt e -> match e with
    | IllegalEscapeChar   -> Format.pp_print_string fmt "illegal escape character"
    | IllegalCharInString -> Format.pp_print_string fmt "illegal character in a string"
    | UnterminatedString  -> Format.pp_print_string fmt "unterminated string"
    | UnterminatedComment -> Format.pp_print_string fmt "unterminated comment"
    | _ -> raise e)

  let throw lb exn =
    let loc = Loc.extract (lb.lex_start_p, lb.lex_curr_p) in
    raise (Loc.Located (loc, exn))

  let escape_char lb = function
    | '\\' -> '\\' | 'n'  -> '\n' | 'r'  -> '\r' | 't'  -> '\t'
    | 'b'  -> '\b' | '\'' -> '\'' | '"'  -> '"'
    | _ -> throw lb IllegalEscapeChar

  let string_to_char s fmt = Scanf.sscanf s fmt Char.chr

  let get_lx lb = (lb.lex_start_p, lb.lex_start_pos)
  let set_lx lb (p,q) = lb.lex_start_p <- p; lb.lex_start_pos <- q
  let mix_lx act lx lb = if act then lx else get_lx lb
}

let quote   = '\''
let newline = '\r'? '\n'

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

rule token st = parse
  | ' '+
      { token st lexbuf }
  | ('\t'+ as tb) ' '*
      { new_tabs st lexbuf tb; token st lexbuf }
  | newline
      { new_line st lexbuf; token st lexbuf }
  | "[@" ' '* (attr_char+ (' '+ attr_char+)* as s) ' '* "]"
      { add st lexbuf (ATTRIBUTE s) }
  | lident as id
      { add st lexbuf (try Hashtbl.find keywords id with Not_found -> LIDENT id) }
  | core_lident as id
      { add st lexbuf (CORE_LIDENT id) }
  | uident as id
      { add st lexbuf (UIDENT id) }
  | core_uident as id
      { add st lexbuf (CORE_UIDENT id) }
  | dec dec_sep* as s
      { let l = Number.(int_literal ILitDec ~neg:false (Lexlib.remove_underscores s)) in
        add st lexbuf (INTEGER l) }
  | '0' ['x' 'X'] (hex hex_sep* as s)
      { let l = Number.(int_literal ILitHex ~neg:false (Lexlib.remove_underscores s)) in
        add st lexbuf (INTEGER l) }
  | '0' ['o' 'O'] (oct oct_sep* as s)
      { let l = Number.(int_literal ILitOct ~neg:false (Lexlib.remove_underscores s)) in
        add st lexbuf (INTEGER l) }
  | '0' ['b' 'B'] (bin bin_sep* as s)
      { let l = Number.(int_literal ILitBin ~neg:false (Lexlib.remove_underscores s)) in
        add st lexbuf (INTEGER l) }
  | (dec+ as s) ".."
      { let l = Number.(int_literal ILitDec ~neg:false s) in
        add st lexbuf (INTEGER l);
        add st lexbuf ~shift:(String.length s) DOTDOT; }
  | '0' ['x' 'X'] (hex+ as s) ".."
      { let l = Number.(int_literal ILitHex ~neg:false s) in
        add st lexbuf (INTEGER l);
        add st lexbuf ~shift:(String.length s + 2) DOTDOT; }
  | (dec+ as i)     ("" as f)    ['e' 'E'] (['-' '+']? dec+ as e)
  | (dec+ as i) '.' (dec* as f) (['e' 'E'] (['-' '+']? dec+ as e))?
  | (dec* as i) '.' (dec+ as f) (['e' 'E'] (['-' '+']? dec+ as e))?
      { let e = Option.map Lexlib.remove_leading_plus e in
        let l = Number.real_literal ~radix:10 ~neg:false ~int:i ~frac:f ~exp:e in
        add st lexbuf (REAL l) }
  | '0' ['x' 'X'] (hex+ as i) ("" as f) ['p' 'P'] (['-' '+']? dec+ as e)
  | '0' ['x' 'X'] (hex+ as i) '.' (hex* as f) (['p' 'P'] (['-' '+']? dec+ as e))?
  | '0' ['x' 'X'] (hex* as i) '.' (hex+ as f) (['p' 'P'] (['-' '+']? dec+ as e))?
      { let e = Option.map Lexlib.remove_leading_plus e in
        let l = Number.real_literal ~radix:16 ~neg:false ~int:i ~frac:f ~exp:e in
        add st lexbuf (REAL l) }
  | quote (lalpha suffix as id)
      { add st lexbuf (QUOTE_LIDENT id) }
  | "_"
      { add st lexbuf UNDERSCORE }
  | ","
      { add st lexbuf COMMA }
  | "("
      { add st lexbuf LEFTPAR }
  | ")"
      { add st lexbuf RIGHTPAR }
  | "{"
      { add st lexbuf LEFTBRC }
  | "}"
      { add st lexbuf RIGHTBRC }
  | ":"
      { add st lexbuf COLON }
  | ";"
      { add st lexbuf SEMICOLON }
  | "->"
      { add st lexbuf RARROW }
  | "->'" (lalpha suffix as id)
      { add st lexbuf RARROW;
        add st lexbuf ~shift:2 (QUOTE_LIDENT id) }
  | "<-"
      { add st lexbuf LARROW }
(*
  | "<->"
      { add st lexbuf LRARROW }
*)
  | "&&"
      { add st lexbuf AMPAMP }
  | "||"
      { add st lexbuf BARBAR }
  | "."
      { add st lexbuf DOT }
  | ".."
      { add st lexbuf DOTDOT }
  | "&"
      { add st lexbuf AMP }
  | "|"
      { add st lexbuf BAR }
(*
  | "<"
      { add st lexbuf LT }
  | ">"
      { add st lexbuf GT }
  | "<>"
      { add st lexbuf LTGT }
*)
  | "="
      { add st lexbuf EQUAL }
  | "-"
      { add st lexbuf MINUS }
  | "["
      { add st lexbuf LEFTSQ }
  | "]"
      { add st lexbuf RIGHTSQ }
  | "]" (quote+ as s)
      { add st lexbuf (RIGHTSQ_QUOTE s) }
  | ")" (quote alpha suffix core_suffix* as s)
      { add st lexbuf (RIGHTPAR_QUOTE s) }
  | ")" ('_' alpha suffix core_suffix* as s)
      { add st lexbuf (RIGHTPAR_USCORE s) }
  | op_char_0 op_char_1* quote* as s
      { add st lexbuf (OP0 s) }
  | op_char_1+ quote* as s
      { add st lexbuf (OP1 s) }
  | op_char_12* op_char_2 op_char_12* quote* as s
      { add st lexbuf (OP2 s) }
  | op_char_123* op_char_3 op_char_123* quote* as s
      { add st lexbuf (OP3 s) }
  | op_char_1234* op_char_4 op_char_1234* quote* as s
      { add st lexbuf (OP4 s) }
  | '"'
      { let lx = get_lx lexbuf in
        string st lx lx true (Buffer.create 256) lexbuf }
  | "-{"
      { comment st (get_lx lexbuf) lexbuf; token st lexbuf }
  | "--" [^ '\r' '\n' ]*
      { token st lexbuf }
  | eof
      { add st lexbuf EOF }
  | _ as c
      { Lexlib.illegal_character c lexbuf }

and string st lxp lxq act buf = parse
  | ' '+ as s
      { if act then Buffer.add_string buf s;
        string st lxp lxq act buf lexbuf }
  | ('\t'+ as tb) ' '*
      { if act then throw lexbuf IllegalCharInString
               else new_tabs st lexbuf tb;
        string st lxp lxq act buf lexbuf }
  | '"'
      { set_lx lexbuf lxq;
        add st lexbuf (STRING (Buffer.contents buf)) }
  | "\\" [' ' '\t']* newline
      { set_lx lexbuf lxq;
        add st lexbuf (PRESTRING (Buffer.contents buf));
        new_line st lexbuf; Buffer.clear buf;
        string st lxp lxq false buf lexbuf }
  | "\\" (['0'-'1'] dec dec as c)
  | "\\" ('2' ['0'-'4'] dec as c)
  | "\\" ('2' '5' ['0'-'5'] as c)
      { Buffer.add_char buf (string_to_char c "%3d");
        string st lxp (mix_lx act lxq lexbuf) true buf lexbuf }
  | "\\x" (hex hex as c)
      { Buffer.add_char buf (string_to_char c "%2x");
        string st lxp (mix_lx act lxq lexbuf) true buf lexbuf }
  | "\\o" (['0'-'3'] oct oct as c)
      { Buffer.add_char buf (string_to_char c "%3o");
        string st lxp (mix_lx act lxq lexbuf) true buf lexbuf }
  | "\\" (_ as c)
      { Buffer.add_char buf (escape_char lexbuf c);
        string st lxp (mix_lx act lxq lexbuf) true buf lexbuf }
  | ['\033' '\035'-'\091' '\093'-'\126']+ as s  (* omit '"' and '\\' *)
      { Buffer.add_string buf s;
        string st lxp (mix_lx act lxq lexbuf) true buf lexbuf }
  | eof
      { set_lx lexbuf lxp; throw lexbuf UnterminatedString }
  | _
      { throw lexbuf IllegalCharInString }

and comment st lxp = parse
  | "}-"
      { () }
  | "-{"
      { comment st (get_lx lexbuf) lexbuf; comment st lxp lexbuf }
  | '"'
      { comment_string st (get_lx lexbuf) lexbuf; comment st lxp lexbuf }
  | ' '+
      { comment st lxp lexbuf }
  | ('\t'+ as tb) ' '*
      { new_tabs st lexbuf tb; comment st lxp lexbuf }
  | newline
      { new_line st lexbuf; comment st lxp lexbuf }
  | eof
      { set_lx lexbuf lxp; throw lexbuf UnterminatedComment }
  | _ as c
      { let n = Lexlib.utf8_extra_bytes c in
        if n > 0 then Lexlib.adjust_pos lexbuf n;
        comment st lxp lexbuf }

and comment_string st lxp = parse
  | '"'
      { () }
  | ' '+
      { comment_string st lxp lexbuf }
  | ('\t'+ as tb) ' '*
      { new_tabs st lexbuf tb; comment_string st lxp lexbuf }
  | newline
      { new_line st lexbuf; comment_string st lxp lexbuf }
  | '\\' ['"' '\\']
      { comment_string st lxp lexbuf }
  | eof
      { set_lx lexbuf lxp; throw lexbuf UnterminatedString }
  | _ as c
      { let n = Lexlib.utf8_extra_bytes c in
        if n > 0 then Lexlib.adjust_pos lexbuf n;
        comment_string st lxp lexbuf }

{
  let next st lb =
    if Queue.is_empty st.queue then token st lb;
    Queue.pop st.queue

  let parse file c =
    let st = create 8 in
    let lb = from_channel c in
    Why3.Loc.set_file file lb;
    Why3.Loc.with_location (Mome_parser.top_level (next st)) lb
}
