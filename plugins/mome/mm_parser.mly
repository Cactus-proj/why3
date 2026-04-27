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

%{
open Lexing
open Why3
open Ptree
open Mm_ptree

let floc s e = Loc.extract (s,e)

let add_attr_id id l = { id with id_ats = List.rev_append id.id_ats l }
let add_attr_pexpr e l = { e with pe_ats = List.rev_append e.pe_ats l }

let mk_id s b e = { id_str = s; id_ats = []; id_loc = floc b e }
let mk_pexpr d b e = { pe_desc = d; pe_loc = floc b e; pe_ats = [] }
let mk_ppat  d b e = { pp_desc = d; pp_loc = floc b e }

let mk_pescope q e = { e with pe_desc = PEscope (q, e.pe_desc) }
let mk_ppscope q p = { p with pp_desc = PPscope (q, p.pp_desc) }

let mk_peseq h t b e =
  let l = match t.pe_desc with
    | PEseq l -> h :: l
    | _       -> [h; t] in
  mk_pexpr (PEseq l) b e

let mk_pefield g m n t = { pf_name = n; pf_ghst = g; pf_muta = m; pf_type = t }

let mk_peapp sp e al =
  List.fold_left (fun e (a,ep) -> mk_pexpr (PEapp (e, a)) sp ep) e al

let rec update_psig p s = match p.pp_desc with
  | PPwild    -> s
  | PPident i -> { s with ps_name = Some i }
  | PPghost _ when s.ps_ghost -> Loc.errorm ~loc:p.pp_loc
      "this function is already marked as ghost"
  | PPptr _ when s.ps_lval -> Loc.errorm ~loc:p.pp_loc
      "this function is already marked as an accessor"
  | PPghost p -> update_psig p { s with ps_ghost = true }
  | PPptr p   -> update_psig p { s with ps_lval = true }
  | _ -> Loc.errorm ~loc:p.pp_loc "invalid function name"

let rec qv_of_pat t p = match p.pp_desc with
  | PPident i -> { qv_ident = i; qv_cast = t }
  | PPghost p -> qv_of_pat t p
  | PPptr   p ->
         Loc.errorm ~loc:p.pp_loc "quantified variables cannot be mutable"
  | _ -> Loc.errorm ~loc:p.pp_loc "invalid quantified variable"

let pe_tuple = function [p] -> p.pe_desc | l -> PEtup l
let pp_tuple = function [p] -> p.pp_desc | l -> PPtup l

let rec ghost_ppat p = { p with pp_desc = PPghost p }

let rec cast_ppat t p = match p.pp_desc with
  | PPghost q -> { p with pp_desc = PPghost (cast_ppat t q) }
  | PPptr q   -> { p with pp_desc = PPptr   (cast_ppat t q) }
  | _ ->         { p with pp_desc = PPcast  (p, t) }

let is_core_ident id =
  (* let is_alpha = Char.Ascii.is_letter in *)
  let is_alpha c = let c = Char.code c in
    (Char.code 'a' <= c && c <= Char.code 'z') ||
    (Char.code 'A' <= c && c <= Char.code 'Z') in
  List.exists (fun s -> s <> "" && is_alpha s.[0])
              (List.tl @@ String.split_on_char '\'' id.id_str)

let pat_var_of_qualid loc = function
  | Qident i when is_core_ident i -> Loc.error ~loc Error
  | Qident i -> { pp_desc = PPident i; pp_loc = i.id_loc }
  | Qdot _ -> Loc.error ~loc Error

let rec pat_var_of_pty loc ploc = function
  | PTptr t -> { pp_desc = PPptr (pat_var_of_pty loc ploc t); pp_loc = ploc }
  | PTapp (q, []) -> pat_var_of_qualid loc q
  | _ -> Loc.error ~loc Error

let pat_var_of_pp_cast loc p = match p.pp_desc with
  | PPcast (_, t) -> pat_var_of_pty loc p.pp_loc t
  | _ -> p

let core_ident_error = format_of_string
  "Symbol %s cannot be user-defined. User-defined symbols cannot use ' \
    before a letter. You can only use ' followed by _ or a number."

let bad_semi_error = format_of_string
  "This instruction cannot be followed by a semi-colon."

let equiv_imply_error = format_of_string
  "An implication to the right of an equivalence must be put \
    in parentheses."

let no_ret_error = format_of_string
  "Return type and/or outcomes must be specified here."

(*
let bad_rec_error = format_of_string
  "This function definition cannot appear in a flat definition group"

let bad_flat_error = format_of_string
  "This flat definition cannot appear in a function definition group"
*)

let () = Exn_printer.register (fun fmt exn -> match exn with
  | Error -> Format.pp_print_string fmt "syntax error"
  | _ -> raise exn)

%}

%token <string> LIDENT CORE_LIDENT QUOTE_LIDENT UIDENT CORE_UIDENT
%token <string> OP0 OP1 OP2 OP3 OP4 AMPS
%token <Why3.Number.int_constant> INTEGER
%token <Why3.Number.real_constant> REAL
%token <string> STRING
%token <string> ATTRIBUTE
%token <Why3.Loc.position> POSITION
%token <Mm_ptree.range> RANGE
%token <string> RPAR_USCORE (* )_spec *)
%token <string> RPAR_QUOTE (* )'spec *)
%token <string> RSQB_QUOTE (* ]' *)
%token <int> DOT_INT

%token  AND ANY AS ASK ASSERT ASSUME
        DEF DO ELSE END ENSURES
        EXISTS EXPECTS
        FALSE FUN FOR FORALL GHOST
        IF IMPORT IN INVARIANT
        LET MODULE NOT OUT
        REC REPLIES RETURN RETURNS
        THEN TRUE TYPE USE VAL
        VARIANT WHEN WHERE WHILE WITH

%token  AMP AMPAMP
        BAR BARBAR
        COLON COMMA
        DOT DOTDOT
        EQUAL
        (*GT*) GTGT
        LARROW LCBR LCBR_RECORD
        LPAR LRARROW
        LSQB (*LT*) LTLT
        MINUS
        RARROW RCBR RDARROW RPAR RSQB
        SEMI (*TILDE*)
        UNDERSCORE

%token EOF

%nonassoc below_WHERE
%nonassoc WHERE
%nonassoc below_AND
%nonassoc AND
%nonassoc below_BAR
%nonassoc BAR
%nonassoc below_SEMI below_ELSE
%nonassoc DOT ELSE SEMI
%nonassoc below_RANGE
%nonassoc DOTDOT LARROW RANGE
(*
%nonassoc below_COMMA
%nonassoc COMMA
%nonassoc below_COLON
%nonassoc COLON         (* disambiguate { f : s } *)
*)
%right LRARROW RARROW
%right BARBAR
%right AMPAMP
%nonassoc GTGT
%nonassoc NOT
%right OP4 EQUAL (*TILDE LT GT*)
%left OP3 MINUS
%left OP2
%left OP1 AMPS
%nonassoc above_infix
%nonassoc GHOST
%nonassoc INTEGER REAL (* stronger than MINUS *)
%nonassoc AMP
%nonassoc DOT_INT LSQB LCBR_RECORD
%nonassoc OP0

%start <Mm_ptree.pfile> top_level

%%

top_level:
| l=top_level_decl* EOF   { l }
| l=mome_module+ EOF      { l }

mome_module:
| MODULE i=attrs(uident_nq) d=top_level_decl* END
  { PDmod (i, d) }

top_level_decl:
| DEF l=defn_list
  { PDdef l }
| VAL v=proto_var COLON t=ty
  { PDval (cast_ppat t v) }
| VAL v=proto_name COLON FUN s=proto_signature
  { PDabs (update_psig v s) }
| VAL p=prototype
  { PDabs p }
| USE m=qualid(uident) i=module_name?
  { PDuse (m, i) }
| TYPE t=separated_nonempty_list(AND, type_decl)
  { PDtyp t }

module_name:
| AS i=uident
  { i }

(* Types *)

type_decl:
| n=attrs(lident_nq) a=quote_lident* t=type_defn? i=type_invariant*
  { { pt_name = n; pt_args = a; pt_defn = t; pt_invt = i; } }

type_defn:
| EQUAL ioption(BAR) l=separated_nonempty_list(BAR, type_case) { PTadt l }
| EQUAL t=ty                                                   { PTexp t }

type_case: i=attrs(uident_nq) b=type_case_body { i, b }

type_case_body:
| LCBR        f=type_fields RCBR  { PBrec f }
| LCBR_RECORD f=type_fields RCBR  { PBrec f }
| l=type_alt_fields*              { PBrec (List.concat l) }

type_fields:
| b=field_flags n=field_name COLON t=ty ioption(SEMI)       { [b n t] }
| b=field_flags n=field_name COLON t=ty SEMI l=type_fields  { b n t :: l }

field_flags:
| GHOST AMP       { mk_pefield true  true }
| GHOST           { mk_pefield true  false }
|       AMP       { mk_pefield false true  }
| (* epsilon *)   { mk_pefield false false }

type_alt_fields:
| q=qLPAR l=ty_alt_field+ COLON t=ty RPAR
  { List.map (fun (m,n) -> mk_pefield false m n (PTscp(q, t))) l }
| q=qLPAR GHOST l=ty_alt_field+ COLON t=ty RPAR
  { List.map (fun (m,n) -> mk_pefield true m n (PTscp (q,t))) l }

ty_alt_field: m=boption(AMP) n=field_name   { m, n }

field_name: i=attrs(lident_nq)  { i }

type_invariant:
| INVARIANT e=expr { e }

(* Definitions *)

(*
defn_list:
| d=defn_flat l=defn_list_flat  { d :: l }
| d=defn_rec  l=defn_list_rec   { d :: l }

defn_list_flat:
| (* epsilon *)                     { [] }
| AND d=defn_flat l=defn_list_flat  { d :: l }
| AND defn_rec
  { Loc.errorm ~loc:(floc $startpos($2) $endpos($2)) bad_rec_error }

defn_list_rec:
| (* epsilon *)                     { [] }
| AND d=defn_rec l=defn_list_rec    { d :: l }
| AND defn_flat
  { Loc.errorm ~loc:(floc $startpos($2) $endpos($2)) bad_flat_error }
*)

defn_list: d=defn_list_mix          { d }

defn_list_mix:
| d=defn_mix %prec below_AND        { [d] }
| d=defn_mix AND l=defn_list_mix    { d :: l }

defn_mix: d=defn_flat | d=defn_rec  { d }

defn_flat:
| p=defn_left_side EQUAL e=expr_where   { PIpatexp (p, e) }
| i=named_out EQUAL o=ident             { PIoutdef (i, o) }

defn_rec:
| p=prototype e=fun_defn_body           { PIfundef (p, e) }

(* Expressions *)

fun_defn_body:
| RDARROW e=expr_where                { e }
| COLON e=expr_where                  { e }
| e=expr_block %prec below_WHERE      { e }
| e=expr_block WHERE d=defn_list_mix
    { mk_pexpr (PEwhere (e, d)) $startpos $endpos }

expr_where:
| e=expr_seq %prec below_WHERE        { e }
| e=expr_seq WHERE l=defn_list_mix
    { mk_pexpr (PEwhere (e, l)) $startpos $endpos }

expr_block:              (* PEscope breaks chains *)
| LCBR e=expr_where RCBR { mk_pescope None e }
| LCBR RCBR              { mk_pexpr (PEtup []) $startpos $endpos }

expr_seq:
| e=expr_prefix(expr_seq)         { e }
| e=expr_short %prec below_SEMI   { e }
| e=expr_short SEMI s=expr_seq    { mk_peseq e s $startpos $endpos }

expr_line:
| e=expr_let        { e }
| e=expr_short      { e }

expr_let:
| e=expr_prefix(expr_line) %prec below_SEMI   { e }
| expr_prefix(expr_line) SEMI
  { Loc.errorm ~loc:(floc $startpos $endpos) bad_semi_error }

expr_prefix(X):
| LET d=defn_list IN e=X
  { mk_pexpr (PEletin  (d, e)) $startpos $endpos }
| ASSERT c=condition IN e=X
  { mk_pexpr (PEassert (c, e)) $startpos $endpos }
| ASSUME c=condition IN e=X
  { mk_pexpr (PEassume (c, e)) $startpos $endpos }
| IMPORT q=qualid(uident) IN e=X
  { mk_pescope (Some q) e }
| a=attr e=expr_prefix(X)
  { add_attr_pexpr e [a] }

expr_short:
| l=expr_tuple s=range r=expr_tuple
  { mk_pexpr (PErange { s with rg_lexp = Some l; rg_rexp = Some r }) $startpos $endpos }
| l=expr_tuple LARROW r=expr_tuple
  { mk_pexpr (PEassign (l, r)) $startpos $endpos }
| e=expr_tuple %prec below_RANGE          { e }

expr_tuple:
| e=expr_left COMMA l=expr_tuple_list
  { mk_pexpr (PEtup (e::l)) $startpos $endpos }
| e=expr                                  { e }

expr_tuple_list:
| e=expr_left COMMA l=expr_tuple_list     { e::l }
| e=expr_right                            { [e] }

expr:
| IF c=condition t=expr_then f=expr_else
  { mk_pexpr (PEif (c, t, f)) $startpos $endpos }
| WHILE c=condition s=loop_spec* e=expr_do
  { mk_pexpr (PEwhile (c, (s, e))) $startpos $endpos }
| FOR i=ident IN c=expr_line s=loop_spec* e=expr_do
  { mk_pexpr (PEfor (i, c, (s, e))) $startpos $endpos }
| ASK e=expr_seq l=expr_with
  { mk_pexpr (PEask (e, l)) $startpos $endpos }
| FORALL v=quant_prefix DOT e=expr_right
  { mk_pexpr (PEforall (v, e)) $startpos $endpos }
| EXISTS v=quant_prefix DOT e=expr_right
  { mk_pexpr (PEexists (v, e)) $startpos $endpos }
| RETURN e=expr_line
  { let i = mk_id "" $endpos($1) $endpos($1) in
    let o = mk_pexpr (PEout i) $startpos $endpos($1) in
    mk_pexpr (PEapp (o, e)) $startpos $endpos }
| OUT i=ident a=expr_args
  { let o = mk_pexpr (PEout i) $startpos $endpos(i) in
    mk_peapp $startpos o a }
| GHOST COLON e=expr_seq
  { mk_pexpr (PEghost e) $startpos $endpos }
| GHOST e=expr_block
  { mk_pexpr (PEghost e) $startpos $endpos }
| e=expr_lambda
  { mk_pexpr e $startpos $endpos }
| e=expr_ltt
  { e }
| e=expr_common(expr,expr_right,expr_args,expr_gtt)
  { e }

expr_left:
| e=expr_common(expr_left,expr_left,expr_args_l,expr_gtt_l)
  { e }

expr_right: e=expr_let | e=expr   { e }

expr_common(E,R,A,C):
| e=expr_head a=A
  { mk_peapp $startpos e a }
| e=expr_left GTGT a=attr* c=C
  { add_attr_pexpr (mk_pexpr (c e) $startpos $endpos) a }
| e=expr_left LRARROW r=R
  { let c = match r.pe_desc with
      | PEimply _ -> Loc.errorm ~loc:r.pe_loc equiv_imply_error
      | PEequiv c -> e::c | _ -> [e;r] in
    mk_pexpr (PEequiv c) $startpos $endpos }
| e=expr_left RARROW r=R
  { mk_pexpr (PEimply (e, r)) $startpos $endpos }
| e=expr_left AMPAMP r=R
  { mk_pexpr (PEand (e, r)) $startpos $endpos }
| e=expr_left BARBAR r=R
  { mk_pexpr (PEor (e, r)) $startpos $endpos }
| NOT r=R
  { mk_pexpr (PEnot r) $startpos $endpos }
| GHOST r=R
  { mk_pexpr (PEghost r) $startpos $endpos }
| l=expr_left o=infix_op_4 r=R
  { let o = mk_pexpr (PEident (Qident o)) $startpos(o) $endpos(o) in
    let c = match r.pe_desc with
      | PEchain c -> l::o::c | _ -> [l;o;r] in
    mk_pexpr (PEchain c) $startpos $endpos }
| l=expr_left o=infix_op_123 r=R
  { let o = mk_pexpr (PEident (Qident o)) $startpos(o) $endpos(o) in
    let l = mk_pexpr (PEapp (o, l)) $startpos $endpos(o) in
    mk_pexpr (PEapp (l, r)) $startpos $endpos }
| o=prefix_op e=R %prec above_infix
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos(o) in
    mk_pexpr (PEapp (o, e)) $startpos $endpos }
| c=minus_numeral
  { mk_pexpr (PEconst c) $startpos $endpos }
| a=attr e=E %prec above_infix
  { add_attr_pexpr e [a] }

expr_then:
| THEN e=expr_line                { e }
| THEN COLON e=expr_seq           { e }
| ioption(THEN) e=expr_block      { e }

expr_else:
| ELSE e=expr_line                { e }
| ELSE e=expr_block               { e }
| ELSE COLON e=expr_seq           { e }
| (* epsilon *) %prec below_ELSE  { mk_pexpr (PEtup []) $endpos $endpos }

expr_do:
| DO e=expr_line                  { e }
| DO COLON e=expr_seq             { e }
| ioption(DO) e=expr_block        { e }

expr_with:
| ioption(WITH) LCBR BAR? b=expr_branches RCBR  { b }
| WITH BAR? b=expr_branches                     { b }

expr_branches:
| o=outcome RDARROW e=expr_seq BAR l=expr_branches    { (o, e) :: l }
| o=outcome RDARROW e=expr_seq %prec below_BAR        { [o, e] }

expr_args:
| e=expr_arg l=expr_args    { (e, $endpos(e)) :: l }
| e=expr_ltt                { [e, $endpos] }
| (* epsilon *)             { [] }

expr_args_l:
| e=expr_arg l=expr_args_l  { (e, $endpos(e)) :: l }
| (* epsilon *)             { [] }

expr_ltt:                   (* PEscope breaks chains *)
| LTLT e=expr_line          { mk_pescope None e }
| LTLT COLON e=expr_seq     { mk_pescope None e }
| AMP e=expr_ltt            { mk_pexpr (PEptr e) $startpos $endpos }
| o=prefix_op_0 e=expr_ltt
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos(o) in
    mk_pexpr (PEapp (o, e)) $startpos $endpos }

expr_gtt:
| o=expr_lambda
  { let o = mk_pexpr o $startpos $endpos in
    fun e -> PEapp (o, e) }
| o=expr_ltt (* rhs >> << lhs *)
  { fun e -> PEapp (o, e) }
| RETURN
  { let i = mk_id "" $endpos $endpos in
    let o = mk_pexpr (PEout i) $startpos $endpos in
    fun e -> PEapp (o, e) }
| OUT i=ident a=expr_args
  { let o = mk_pexpr (PEout i) $startpos $endpos(i) in
    fun e -> PEapp (mk_peapp $startpos o a, e) }
| o=expr_head a=expr_args
  { fun e -> PEapp (mk_peapp $startpos o a, e) }
| GHOST o=expr_gtt
  { fun e -> match o e with
    | PEapp (o, e) -> PEapp (mk_pexpr (PEghost o) $startpos $endpos, e)
    | d ->  let loc = Loc.join e.pe_loc (floc $startpos(o) $endpos) in
            PEghost { pe_desc = d; pe_loc = loc; pe_ats = [] } }
| o=expr_gtt_common
  { o }

expr_gtt_l:
| o=expr_head a=expr_args_l
  { fun e -> PEapp (mk_peapp $startpos o a, e) }
| GHOST o=expr_gtt_l
  { fun e -> match o e with
    | PEapp (o, e) -> PEapp (mk_pexpr (PEghost o) $startpos $endpos, e)
    | d ->  let loc = Loc.join e.pe_loc (floc $startpos(o) $endpos) in
            PEghost { pe_desc = d; pe_loc = loc; pe_ats = [] } }
| o=expr_gtt_common
  { o }

expr_gtt_common:
| NOT
  { fun e -> PEnot e }
| AMP
  { fun e -> PEptr e }
| GHOST
  { fun e -> PEghost e }
| o=prefix_op
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos in
    fun e -> PEapp (o, e) }
| o=prefix_op_0
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos in
    fun e -> PEapp (o, e) }

expr_lambda:
| FUN p=proto_signature e=fun_defn_body
  { PEfun (p, e) }
| REC p=proto_name s=proto_signature e=fun_defn_body
  { PEfun (update_psig p s, e) }

expr_arg:
| e=expr_head   { e }
| qLPAR i=named_out COLON o=ident RPAR
  { mk_pexpr (PEoutdef (i, o)) $startpos $endpos }
  (* TODO: warning if a qualifier is given *)

expr_head:
| q=qualid(uident)
  { mk_pexpr (PEident q) $startpos $endpos }
| q=qualid(lident)
  { mk_pexpr (PEident q) $startpos $endpos }
| q=qualid(lident_op)
  { mk_pexpr (PEident q) $startpos $endpos }
| q=qualid(preceded(LPAR,preceded(DOT,terminated(lident,RPAR))))
  { mk_pexpr (PEfield q) $startpos $endpos }
| qLPAR i=DOT_INT RPAR
  { mk_pexpr (PEtupfld i) $startpos $endpos }
| c=literal
  { mk_pexpr (PEconst c) $startpos $endpos }
| TRUE
  { mk_pexpr PEtrue $startpos $endpos }
| FALSE
  { mk_pexpr PEfalse $startpos $endpos }
| AMP e=expr_head
  { mk_pexpr (PEptr e) $startpos $endpos }
| o=prefix_op_0 e=expr_head
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos(o) in
    mk_pexpr (PEapp (o, e)) $startpos $endpos }
| e=expr_sub { e }

expr_dot:
| q=qualid(lident)
  { mk_pexpr (PEident q) $startpos $endpos }
| o=prefix_op_0 e=expr_dot
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos(o) in
    mk_pexpr (PEapp (o, e)) $startpos $endpos }
| e=expr_sub { e }

expr_sub:
| e=expr_dot DOT o=expr_field
  { o e }
| e=expr_dot f=DOT_INT
  { let o = mk_pexpr (PEtupfld f) $startpos(f) $endpos in
    mk_pexpr (PEapp (o, e)) $startpos $endpos }
| qLPAR RPAR
  { mk_pexpr (PEtup []) $startpos $endpos }
| q=qLPAR e=expr_paren RPAR (* PEscope breaks chains *)
  { mk_pescope q e }
| e=expr_head o=expr_access
  { mk_pexpr (o e) $startpos $endpos }

expr_paren:
| l=expr_cast_list  { mk_pexpr (pe_tuple l) $startpos $endpos }
| e=expr_where      { e }

expr_field:
| o=prefix_op_0 f=expr_field
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos(o) in
    fun e -> let loc = Loc.join e.pe_loc (floc $startpos $endpos) in
             { pe_desc = PEapp (o, f e); pe_loc = loc; pe_ats = [] } }
| f=qualid(lident)
  { let o = mk_pexpr (PEfield f) $startpos $endpos in
    fun e -> let loc = Loc.join e.pe_loc (floc $startpos $endpos) in
             { pe_desc = PEapp (o, e); pe_loc = loc; pe_ats = [] } }
| o=expr_access
  { fun e -> let loc = Loc.join e.pe_loc (floc $startpos $endpos) in
             { pe_desc = o e; pe_loc = loc; pe_ats = [] } }

expr_access:
| LCBR_RECORD l=semi_list(expr_field_bind) RCBR
  { fun e -> PErecord (e, l) }
| LSQB l=semi_list(expr_line_or_half_range) rb=rsqb
  { let i = mk_id rb $startpos $endpos in
    let o = mk_pexpr (PEident (Qident i)) $startpos $endpos in
    fun e -> PEaccess (e, o, l) }

expr_field_bind:
| f=qualid(lident) COLON r=expr_line            { f, r }
| f=qualid(lident)
  { let (Qident i | Qdot (_, i)) = f in
    f, mk_pexpr (PEident (Qident i)) $startpos $endpos }

expr_line_or_half_range:
| e=expr_line  { e }
| l=expr_tuple s=range
  { mk_pexpr (PErange { s with rg_lexp = Some l }) $startpos $endpos }
| s=range r=expr_tuple
  { mk_pexpr (PErange { s with rg_rexp = Some r }) $startpos $endpos }
| s=range
  { mk_pexpr (PErange s) $startpos $endpos }

range:
| DOTDOT    { { rg_lexp = None; rg_linc = true; rg_rise = true;
                rg_rinc = false; rg_rexp = None } }
| s=RANGE   { s }

(* Type-cast expressions *)

expr_cast_list:
| e=expr_left COMMA l=expr_cast_list      { e::l }
| e=expr_cast COMMA l=expr_cast_list      { e::l }
| e=expr_cast COMMA l=expr_tuple_list     { e::l }
| e=expr_cast                             { [e] }

expr_cast:
| e=expr_left COLON t=ty
  { mk_pexpr (PEcast (e, t)) $startpos $endpos }

(* Quantified variables *)

quant_prefix:
| v=quant_vars t=quant_trigs    { { qp_vars = v; qp_trigs = t } }

quant_vars:
| v=proto_var              c=quant_vars_cast t=quant_vars_tail
  { c v :: t }
| v=proto_var l=proto_arg+ c=quant_vars_cast t=quant_vars_tail
  { c v :: List.map c l @ t }

%inline quant_vars_cast:
| COLON t=ty      { qv_of_pat (Some t) }
| (* epsilon *)   { qv_of_pat None }

%inline quant_vars_tail:
| COMMA v=quant_vars    { v }
| (* epsilon *)         { [] }

quant_trigs:
| LSQB l=separated_list(BAR, comma_list(expr_left)) RSQB  { l }
| (* epsilon *)                                           { [] }

(* Conditions for "if", "while", "when" *)

condition:
| c=condition_single                  { c }
| c=expr_prefix(condition)            { c }
| e=expr_short SEMI s=condition
  { mk_peseq e s $startpos $endpos }
| s=condition_single AND c=condition
  { mk_pexpr (PEconj (s, c)) $startpos $endpos }
| DOTDOT
  { mk_pexpr PEhole $startpos $endpos }

condition_single:
| c=expr_short      { c }
| c=condition_any   { c }

condition_any:
| ANY p=defn_left_side EQUAL e=expr_seq
  { mk_pexpr (PEany (p, e)) $startpos $endpos }
| ANY v=quant_prefix DOT e=expr_seq
  { mk_pexpr (PEeps (v, e)) $startpos $endpos }
| a=attr c=condition_any
  { add_attr_pexpr c [a] }

(* Loop invariants and variants *)

loop_spec:
| INVARIANT c=condition   { PLinvariant c }
| VARIANT v=variant       { PLvariant v }

variant:
| l=comma_list(variant_single)
  { mk_pexpr (PEtup l) $startpos $endpos }

variant_single:
| e=expr_left
  { e }
(* TODO: elaborate
| expr WITH qualid(lident)
  { dummy_expr }
| expr WITH qualid(lident_op)
  { dummy_expr }
*)

(* Prototypes *)

prototype:
| v=proto_name p=proto_param s=proto_signature
  { update_psig v { s with ps_params = p @ s.ps_params } }

%inline defn_left_side: p=pat_short | p=pat_short_cast
                                    | p=proto_op  { p }
%inline proto_name:     p=proto_var | p=proto_op  { p }
%inline proto_op:       b=binder_flags p=pat_op   { b p }
%inline proto_var:      b=binder_flags p=pat_var  { b p }
%inline proto_arg:      b=ref_flags    p=pat_var  { b p }

proto_signature:
| p=proto_param* c=proto_cast? s=proto_spec*
  { { ps_name = None; ps_lval = false; ps_ghost = false;
      ps_params = List.concat p; ps_cast = c; ps_spec = s } }

proto_param:
| p=pat_arg
  { [None, PApat p] }
| q=qLPAR v=proto_arg l=proto_arg+ COLON t=ty s=pat_spec* RPAR
  { let cast p = q, PApat (cast_ppat t p) in
    List.map cast (v::l) @ List.map (fun s -> q, PAspec s) s }
| q=qLPAR GHOST v=proto_arg l=proto_arg+ COLON t=ty s=pat_spec* RPAR
  { let cast p = q, PApat (ghost_ppat (cast_ppat t p)) in
    List.map cast (v::l) @ List.map (fun s -> q, PAspec s) s }
| q=qLPAR v=proto_name COLON FUN s=proto_signature RPAR
  { [q, PAfun (update_psig v s)] }
| q=qLPAR p=defn_left_side EQUAL e=expr_where RPAR
  { [q, PAinit (p, e)] }
| q=qLPAR LET d=defn_list RPAR
  { [q, PAlet d] }

proto_cast:
| RARROW BAR? l=separated_nonempty_list(BAR, proto_cast_line)  { l }
| RARROW                                                      { [] }

proto_cast_line:
| p=proto_cast_normal               { POpat (mk_ppat p $startpos $endpos) }
| i=named_out l=proto_out_param*    { POnamed (i, List.concat l) }

proto_cast_normal:
| q=qLPAR l=comma_list(proto_var_cast) AS a=pat_as RPAR
  { let p = mk_ppat (pp_tuple l) $startpos(l) $endpos(l) in
    PPas (mk_ppscope q p, mk_ppscope q a) }
| q=qLPAR l=comma_list(proto_var_cast) RPAR
| q=qLPAR l=proto_ret_with_ghost RPAR { pp_tuple (List.map (mk_ppscope q) l) }
| l=comma_list(proto_ret)                                       { pp_tuple l }

proto_out_param:
| p=pat_ty(ty_arg)                      { [None, PApat p] }
| q=qLPAR p=proto_ghost RPAR            { [   q, PApat p] }
| q=qLPAR s=proto_out_param_fun RPAR       { [q, PAfun s] }
| q=qLPAR GHOST s=proto_out_param_fun RPAR
  { [q, PAfun { s with ps_ghost = true }] }
| q=qLPAR v=proto_name COLON s=proto_out_param_fun RPAR
  { [q, PAfun (update_psig v s)] }
| q=qLPAR v=proto_var COLON t=ty RPAR
  { [q, PApat (cast_ppat t v)] }
| q=qLPAR l=proto_out_params t=ty RPAR
  { List.map (fun p -> q, PApat (cast_ppat t p)) l }
| q=qLPAR GHOST l=proto_out_params t=ty RPAR
  { List.map (fun p -> q, PApat (ghost_ppat (cast_ppat t p))) l }

proto_out_params:
| b=ref_flags i=qualid(lident) l=proto_out_param_tail
  { let p = pat_var_of_qualid (fst l) i in
    b p :: List.map (pat_var_of_pp_cast (fst l)) (snd l) }
| b=ref_flags i=lident_nq a=attr+ l=proto_arg+ COLON
  { let pd = PPident (add_attr_id i a) in
    b (mk_ppat pd $startpos(i) $endpos(a)) :: l }
| b=ref_flags UNDERSCORE l=proto_arg+ COLON
  { b (mk_ppat PPwild $startpos($2) $endpos($2)) :: l }

proto_out_param_tail:
| t=pat_ty(ty_arg) l=proto_out_param_tail
  { fst l, t :: snd l }
| t=pat_ty(ty_arg) COLON
  { floc $startpos($2) $endpos($2), [t] }
| f=ref_flags i=lident_nq a=attr al=attr* l=proto_arg* COLON
  { let loc = floc $startpos(a) $endpos(a) in
    let pd = PPident (add_attr_id i (a::al)) in
    loc, f (mk_ppat pd $startpos(i) $endpos(al)) :: l }
| f=ref_flags UNDERSCORE l=proto_arg* COLON
  { let loc = floc $startpos($2) $endpos($2) in
    loc, f (mk_ppat PPwild $startpos($2) $endpos($2)) :: l }

proto_out_param_fun:
| FUN l=proto_out_param+ c=proto_out_param_cast
  { { ps_name = None; ps_lval = false; ps_ghost = false;
      ps_params = List.concat l; ps_cast = Some c; ps_spec = [] } }

proto_out_param_cast:
| l=proto_cast  { l }
| (* epsilon *) { Loc.errorm ~loc:(floc $startpos $endpos) no_ret_error }

proto_ret_with_ghost:
| t=pat_ty(ty)  COMMA l=proto_ret_with_ghost      { t :: l }
| t=proto_ghost COMMA l=comma_list(proto_ret)     { t :: l }
| t=proto_ghost                                   { [t] }

proto_ret: t=proto_ghost | t=pat_ty(ty)           { t }

proto_ghost: GHOST t=pat_ty(ty)   { mk_ppat (PPghost t) $startpos $endpos }

%inline pat_ty(X): t=X  { cast_ppat t @@ mk_ppat PPwild $startpos $endpos }

proto_var_cast:
| p=proto_var COLON t=ty                          { cast_ppat t p }

proto_spec:
| EXPECTS c=condition                             { PSexpects c }
| ENSURES c=condition                             { PSensures c }
| REPLIES BAR? o=separated_nonempty_list(BAR,
    separated_pair(outcome, RDARROW, condition))  { PSreplies o }
| RETURNS e=expr_seq                              { PSreturns e }
| VARIANT v=variant                               { PSvariant v }

(* Outcomes and patterns *)

outcome:
| l=separated_nonempty_list(BAR, outcome_single)  { l }

outcome_single:
| i=named_out p=proto_param* s=pat_spec*
  { POnamed (i, List.concat p @ List.map (fun s -> None, PAspec s) s) }
| p=pat_line                { POpat p }

named_out:
| OUT i=attrs(ident_nq)     { i }

pat_line:
| p=pat_line s=pat_spec     { mk_ppat (PPspec (p,s)) $startpos $endpos }
| p=pat_short               { p }

pat_spec:
| WHEN c=condition          { PWwhen c }
| WITH l=defn_list          { PWwith l }

pat_short:
| p=pat_tuple AS a=pat_as   { mk_ppat (PPas (p, a)) $startpos $endpos }
| p=pat_tuple               { p }

pat_tuple:
| l=pat_tuple_list          { mk_ppat (pp_tuple l) $startpos $endpos }

pat_tuple_list:
| p=pattern COMMA l=pat_tuple_list    { p::l }
| p=pattern                           { [p] }

pat_as:
| v=proto_var COLON t=ty    { cast_ppat t v }
| v=proto_var               { v }

%inline pattern:
| b=binder_flags p=pat_app  { b p }

%inline pat_app:
| c=qualid(uident) a=pat_arg+   { mk_ppat (PPapp (c, a)) $startpos $endpos }
| p=pat_head                    { p }

pat_arg:
| b=ref_flags p=pat_head    { b p }

%inline pat_head:
| p=pat_sub                 { p }
| qLPAR RPAR                { mk_ppat (PPtup []) $startpos $endpos }
| q=qLPAR p=pat_paren RPAR  { mk_ppscope q p }
| p=pat_sub LCBR_RECORD l=semi_list(pat_field_bind) RCBR
  { mk_ppat (PPfield (p, l)) $startpos $endpos }

%inline pat_sub:
| v=pat_var         { v }
| i=qualid(uident)  { mk_ppat (PPapp (i, [])) $startpos $endpos }

pat_paren:
| p=pat_line BAR l=separated_nonempty_list(BAR, pat_line)
  { mk_ppat (PPor (p::l)) $startpos $endpos }
| p=pat_line | p=pat_line_cast          { p }

pat_field_bind:
| f=qualid(lident) COLON r=pat_short      { f, r }
| b=binder_flags f=qualid(lident)
  { let (Qident i | Qdot (_, i)) = f in
    f, b (mk_ppat (PPident i) $startpos $endpos) }

pat_var:
| UNDERSCORE                    { mk_ppat PPwild $startpos $endpos }
| i=attrs(lident_nq)            { mk_ppat (PPident i) $startpos $endpos }

pat_op: i=attrs(lident_op_nq)   { mk_ppat (PPident i) $startpos $endpos }

(* Type-cast patterns *)

pat_line_cast:
| p=pat_line_cast s=pat_spec    { mk_ppat (PPspec (p,s)) $startpos $endpos }
| p=pat_short_cast              { p }

pat_short_cast:
| p=pat_cast_tuple AS a=pat_as  { mk_ppat (PPas (p, a)) $startpos $endpos }
| p=pat_cast_tuple              { p }

pat_cast_tuple:
| l=pat_cast_list               { mk_ppat (pp_tuple l)  $startpos $endpos }

pat_cast_list:
| p=pattern  COMMA l=pat_cast_list      { p::l }
| p=pat_cast COMMA l=pat_cast_list      { p::l }
| p=pat_cast COMMA l=pat_tuple_list     { p::l }
| p=pat_cast                            { [p] }

%inline pat_cast:
| p=pattern COLON t=ty  { cast_ppat t p }

(* Binder flags *)

%inline binder_flags:
| GHOST f=ref_flags   { fun p -> mk_ppat (PPghost (f p)) $startpos $endpos }
|       f=ref_flags   { f }

%inline ref_flags:
| (* epsilon *)   { fun p -> p }
| l=ref_flag+
  { let put b p = { pp_loc  = Loc.join (floc b $endpos) p.pp_loc;
                    pp_desc = PPptr p } in
    List.fold_right put @@ List.concat l }

ref_flag:
| AMP     { let p = $startpos in [p] }
| AMPAMP  { let p = $startpos in [p; { p with pos_cnum = p.pos_cnum + 1 } ] }
| s=AMPS  { let p = $startpos in
            let pos i _ = { p with pos_cnum = p.pos_cnum + i } in
            List.mapi pos @@ List.tl @@ String.split_on_char '&' s }

(* Type annotations *)

ty:
| l=ty_ptr RARROW r=ty        { PTmap (l, r) }
| t=ty_ptr                    { t }

ty_ptr:
| t=ty_single                 { t }
| l=ref_flag+ t=ty_single
  { List.fold_left (fun t _ -> PTptr t) t @@ List.concat l }

ty_single:
| i=qualid(lident) l=ty_arg+  { PTapp (i, l) }
| t=ty_head                   { t }

ty_arg:
| t=ty_head                   { t }
| l=ref_flag+ t=ty_head
  { List.fold_left (fun t _ -> PTptr t) t @@ List.concat l }

ty_head:
| i=qualid(lident)            { PTapp (i, []) }
| v=quote_lident              { PTvar v }
| qLPAR RPAR                  { PTtup [] }
| q=qLPAR t=ty_tuple RPAR     { PTscp (q, t) }

ty_tuple:
| l=comma_list(ty)            { match l with [t] -> t | _ -> PTtup l }

(* Literals *)

minus_numeral:
| MINUS INTEGER           { Constant.(ConstInt (Number.neg_int $2)) }
| MINUS REAL              { Constant.(ConstReal (Number.neg_real $2))}

literal:
| INTEGER                 { Constant.ConstInt  $1 }
| REAL                    { Constant.ConstReal $1 }
| STRING                  { Constant.ConstStr  $1 }

(* Qualified idents *)

qualid(I):
| I                       { Qident $1 }
| qualid(uident) DOT I    { Qdot ($1, $3) }

%inline qLPAR:
| q=qualid(uident) DOT LPAR   { Some q }
| LPAR                        { None }

(* Idents *)

ident:
| uident          { $1 }
| lident          { $1 }

uident:
| UIDENT          { mk_id $1 $startpos $endpos }
| CORE_UIDENT     { mk_id $1 $startpos $endpos }

lident:
| LIDENT          { mk_id $1 $startpos $endpos }
| CORE_LIDENT     { mk_id $1 $startpos $endpos }

quote_lident:
| QUOTE_LIDENT    { mk_id $1 $startpos $endpos }

(* User-defined idents *)

ident_nq:
| uident_nq       { $1 }
| lident_nq       { $1 }

(*
ident_rich_nq:
| uident_nq       { $1 }
| lident_rich_nq  { $1 }

%inline lident_rich_nq:
| lident_nq       { $1 }
| lident_op_nq    { $1 }
*)

lident_nq:
| LIDENT          { mk_id $1 $startpos $endpos }
| CORE_LIDENT     { let loc = floc $startpos $endpos in
                    Loc.errorm ~loc core_ident_error $1 }
uident_nq:
| UIDENT          { mk_id $1 $startpos $endpos }
| CORE_UIDENT     { let loc = floc $startpos $endpos in
                    Loc.errorm ~loc core_ident_error $1 }

(* Symbolic operation names *)

lident_op:
| LPAR lident_op_str RPAR         { mk_id $2 $startpos $endpos }
| LPAR lident_op_str RPAR_USCORE  { mk_id ($2^$3) $startpos $endpos }
| LPAR lident_op_str RPAR_QUOTE   { mk_id ($2^$3) $startpos $endpos }

lident_op_nq:
| LPAR lident_op_str RPAR         { mk_id $2 $startpos $endpos }
| LPAR lident_op_str RPAR_USCORE  { mk_id ($2^$3) $startpos $endpos }
| LPAR lident_op_str RPAR_QUOTE   { let loc = floc $startpos $endpos in
                Loc.errorm ~loc core_ident_error ("(" ^ $2 ^ ")" ^ $3) }

lident_op_str:
| op_symbol                     { Ident.op_infix $1 }
| op_symbol UNDERSCORE          { Ident.op_prefix $1 }
| MINUS     UNDERSCORE          { Ident.op_prefix "-" }
| MINUS                         { Ident.op_infix "-" }
| AMPS                          { Ident.op_infix $1 }
| EQUAL                         { Ident.op_infix "=" }
| OP0 UNDERSCORE?               { Ident.op_prefix $1 }
| LSQB rsqb                     { Ident.op_get $2 }
| LSQB rsqb LARROW              { Ident.op_set $2 }
| LSQB LARROW rsqb              { Ident.op_update $3 }
| LSQB DOTDOT rsqb              { Ident.op_cut $3 }
| LSQB UNDERSCORE DOTDOT rsqb   { Ident.op_rcut $4 }
| LSQB DOTDOT UNDERSCORE rsqb   { Ident.op_lcut $4 }

rsqb:
| RSQB        { "" }
| RSQB_QUOTE  { $1 }

op_symbol:
| OP1 | OP2 | OP3 | OP4   { $1 }
(*
| TILDE                   { "~" }
| LT                      { "<" }
| GT                      { ">" }
*)

%inline prefix_op_0:
| OP0       { mk_id (Ident.op_prefix $1)  $startpos $endpos }

prefix_op:
| op_symbol { mk_id (Ident.op_prefix $1)  $startpos $endpos }
| MINUS     { mk_id (Ident.op_prefix "-") $startpos $endpos }

%inline infix_op_123:
| OP1       { mk_id (Ident.op_infix $1)   $startpos $endpos }
| OP2       { mk_id (Ident.op_infix $1)   $startpos $endpos }
| OP3       { mk_id (Ident.op_infix $1)   $startpos $endpos }
| AMPS      { mk_id (Ident.op_infix $1)   $startpos $endpos }
| MINUS     { mk_id (Ident.op_infix "-")  $startpos $endpos }

%inline infix_op_4:
| OP4       { mk_id (Ident.op_infix $1)   $startpos $endpos }
| EQUAL     { mk_id (Ident.op_infix "=")  $startpos $endpos }
(*
| TILDE     { mk_id (Ident.op_infix "~")  $startpos $endpos }
| LT        { mk_id (Ident.op_infix "<")  $startpos $endpos }
| GT        { mk_id (Ident.op_infix ">")  $startpos $endpos }
*)

(* Attributes and position markers *)

preattrs(E):
| a=attr e=preattrs(E)
  { let (l, e) = e in (a :: l, e) }
| e=E
  { ([], e) }

attrs(X):   X attr* { add_attr_id $1 $2 }

attr:
| ATTRIBUTE { ATstr (Ident.create_attribute $1) }
| POSITION  { ATpos $1 }

(* Lists and options *)

comma_list(X):
| X (*%prec below_COMMA*)     { [$1] }
| X COMMA comma_list(X)       { ($1) :: $3 }

semi_list(X):
| X ioption(SEMI)             { [$1] }
| X SEMI semi_list(X)         { ($1) :: $3 }
