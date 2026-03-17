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
open Why3
open Ptree
open Mm_ptree

let floc s e = Loc.extract (s,e)

let add_attr_id id l = { id with id_ats = List.rev_append id.id_ats l }
let add_attr_pexpr e l = { e with pe_ats = List.rev_append e.pe_ats l }

let mk_id s b e = { id_str = s; id_ats = []; id_loc = floc b e }
let mk_pexpr d b e = { pe_desc = d; pe_loc = floc b e; pe_ats = [] }
let mk_pprot i p c s = { pp_ident = i; pp_params = p; pp_cast = c; pp_spec = s }

let mk_peseq h t b e =
  let l = match t.pe_desc with
    | PEseq l -> h :: l
    | _       -> [h; t] in
  mk_pexpr (PEseq l) b e

let mk_peapp sp e al =
  List.fold_left (fun e (a,ep) -> mk_pexpr (PEapp (e, a)) sp ep) e al

let id_of_proto_var = function
  | PPident i -> Some i
  | PPwild -> None
  | _ -> assert false (* TODO: proper error message *)

let core_ident_error = format_of_string
  "Symbol %s cannot be user-defined. User-defined symbols cannot use ' \
    before a letter. You can only use ' followed by _ or a number."

let bad_semi_error = format_of_string
  "This instruction cannot be followed by a semi-colon."

let equiv_imply_error = format_of_string
  "An implication to the right of an equivalence must be put \
    in parentheses."

let bad_rec_error = format_of_string
  "This function definition cannot appear in a flat definition group"

let bad_flat_error = format_of_string
  "This flat definition cannot appear in a function definition group"

let () = Exn_printer.register (fun fmt exn -> match exn with
  | Error -> Format.pp_print_string fmt "syntax error"
  | _ -> raise exn)

%}

%token <string> LIDENT CORE_LIDENT QUOTE_LIDENT UIDENT CORE_UIDENT
%token <string> OP0 OP1 OP2 OP3 OP4
%token <Why3.Number.int_constant> INTEGER
%token <Why3.Number.real_constant> REAL
%token <string> STRING
%token <string> ATTRIBUTE
%token <Why3.Loc.position> POSITION
%token <string> RPAR_USCORE (* )_spec *)
%token <string> RPAR_QUOTE (* )'spec *)
%token <string> RSQB_QUOTE (* ]' *)
%token <Mm_ptree.slice> SLICE

%token  AND ANY AS ASSERT ASSUME
        DEF ELSE END ENSURES EXISTS EXPECTS
        FALSE FUN FOR FORALL
        IF IMPORT IN INVARIANT
        LET MODULE NOT OUT
        REC REPLIES RETURN RETURNS
        THEN TRUE TRY VAL VARIANT
        WHEN WHERE WHILE WITH

%token  AMP AMPAMP AT
        BAR BARBAR
        COLON COMMA
        DOT DOTDOT
        EQUAL
        (*GT*) GTGT
        LARROW LCBR LPAR LRARROW
        LSQB (*LT*) LTLT
        MINUS
        (*QM*)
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
%nonassoc below_SLICE
%nonassoc DOTDOT LARROW SLICE
%nonassoc below_COMMA
%nonassoc COMMA
(*
%nonassoc below_COLON
%nonassoc COLON         (* disambiguate { f : s } *)
*)
%right LRARROW RARROW
%right BARBAR
%right AMPAMP
%nonassoc NOT
%left GTGT
%right OP4 EQUAL (*TILDE LT GT*)
%left OP3 MINUS
%left OP2
%left OP1
%nonassoc above_infix
%nonassoc INTEGER REAL (* stronger than MINUS *)
%nonassoc LSQB
%nonassoc OP0

%start <Mm_ptree.pfile> top_level

%%

top_level:
| l=top_level_decl* EOF   { l }
| l=coma_module+ EOF      { l }

coma_module:
| MODULE i=attrs(uident_nq) d=top_level_decl* END
  { PDmod (i, d) }

top_level_decl:
| DEF l=defn_list
  { PDdef l }
| VAL v=proto_var COLON t=ty
  { PDval (v, t) }
| VAL v=proto_var COLON FUN s=proto_signature
  { PDabs { s with pp_ident = id_of_proto_var v } }
| VAL i=attrs(lident_op_nq) COLON FUN s=proto_signature
  { PDabs { s with pp_ident = Some i } }
| VAL p=prototype
  { PDabs p }

(* Definitions *)

defn_list:
| d=defn_flat l=defn_list_flat  { d :: l }
| d=defn_rec  l=defn_list_rec   { d :: l }

defn_flat:
| p=pat_tuple EQUAL e=expr_where            { PIpatexp (p, e) }
| i=attrs(lident_op_nq) EQUAL e=expr_where  { PIpatexp (PPident i, e) }
| OUT i=attrs(ident_nq) EQUAL o=ident       { PIoutdef (i, o) }
| OUT i=attrs(ident_nq) COLON o=ident       { PIoutdef (i, o) }

defn_rec:
| p=prototype e=fun_defn_body               { PIfundef (p, e) }

defn_mix: d=defn_flat | d=defn_rec  { d }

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

defn_list_mix:
| d=defn_mix %prec below_AND        { [d] }
| d=defn_mix AND l=defn_list_mix    { d :: l }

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

expr_block:              (* PEtup [e] breaks chains *)
| LCBR e=expr_where RCBR { mk_pexpr (PEtup [e]) $startpos $endpos }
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
  { mk_pexpr (PEscope (q, e)) $startpos $endpos }
| a=attr e=expr_prefix(X)
  { add_attr_pexpr e [a] }

expr_short:
| l=expr_tuple s=slice r=expr_tuple
  { mk_pexpr (PEslice (Some l, s, Some r)) $startpos $endpos }
| l=expr_tuple LARROW r=expr_tuple
  { mk_pexpr (PEassign (l, r)) $startpos $endpos }
| e=expr_tuple %prec below_SLICE          { e }

expr_tuple:
| e=expr %prec below_COMMA                { e }
| e=expr COMMA l=expr_tuple_tail
  { mk_pexpr (PEtup (e::l)) $startpos $endpos }

expr_tuple_tail:
| e=expr COMMA l=expr_tuple_tail    { e::l }
| e=expr %prec below_COMMA          { [e] }
| e=expr_let                        { [e] }

expr:
| IF c=condition t=expr_then f=expr_else
  { mk_pexpr (PEif (c, t, f)) $startpos $endpos }
| WHILE c=condition s=loop_spec* e=expr_block
  { mk_pexpr (PEwhile (c, (s, e))) $startpos $endpos }
| FOR i=ident IN c=expr_line s=loop_spec* e=expr_block
  { mk_pexpr (PEfor (i, c, (s, e))) $startpos $endpos }
| TRY e=expr_where l=expr_with
  { mk_pexpr (PEtry (e, l)) $startpos $endpos }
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
| e=expr_head a=expr_args
  { mk_peapp $startpos e a }
| e=expr_lambda
  { mk_pexpr e $startpos $endpos }
| e=expr_ltt
  { e }
| e=expr GTGT a=attr+ c=expr_gtt
  { add_attr_pexpr (mk_pexpr (c e) $startpos $endpos) a }
| e=expr LRARROW r=expr_right
  { let c = match r.pe_desc with
      | PEimply _ -> Loc.errorm ~loc:r.pe_loc equiv_imply_error
      | PEequiv c -> e::c | _ -> [e;r] in
    mk_pexpr (PEequiv c) $startpos $endpos }
| e=expr RARROW r=expr_right
  { mk_pexpr (PEimply (e, r)) $startpos $endpos }
| e=expr AMPAMP r=expr_right
  { mk_pexpr (PEand (e, r)) $startpos $endpos }
| e=expr BARBAR r=expr_right
  { mk_pexpr (PEor (e, r)) $startpos $endpos }
| NOT r=expr_right
  { mk_pexpr (PEnot r) $startpos $endpos }
| l=expr o=infix_op_4 r=expr_right
  { let o = mk_pexpr (PEident (Qident o)) $startpos(o) $endpos(o) in
    let c = match r.pe_desc with
      | PEchain c -> l::o::c | _ -> [l;o;r] in
    mk_pexpr (PEchain c) $startpos $endpos }
| l=expr o=infix_op_123 r=expr_right
  { let o = mk_pexpr (PEident (Qident o)) $startpos(o) $endpos(o) in
    let l = mk_pexpr (PEapp (o, l)) $startpos $endpos(o) in
    mk_pexpr (PEapp (l, r)) $startpos $endpos }
| o=prefix_op e=expr_right %prec above_infix
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos(o) in
    mk_pexpr (PEapp (o, e)) $startpos $endpos }
| c=minus_numeral
  { mk_pexpr (PEconst c) $startpos $endpos }
| a=attr e=expr %prec above_infix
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

expr_with:
| ioption(WITH) LCBR BAR? b=expr_branches RCBR  { b }
| WITH BAR? b=expr_branches                     { b }

expr_branches:
| o=outcome RDARROW e=expr_seq BAR l=expr_branches    { (o, e) :: l }
| o=outcome RDARROW e=expr_seq %prec below_BAR        { [o, e] }

%inline expr_right:
| e=expr_let                { e }
| e=expr                    { e }

expr_args:
| e=expr_arg l=expr_args    { (e, $endpos(e)) :: l }
| e=expr_ltt                { [e, $endpos] }
| (* epsilon *)             { [] }

expr_args_only:
| e=expr_arg l=expr_args    { (e, $endpos(e)) :: l }
| (* epsilon *)             { [] }

expr_ltt:                   (* PEtup [e] breaks chains *)
| LTLT e=expr_line          { mk_pexpr (PEtup [e]) $startpos $endpos }
| LTLT COLON e=expr_seq     { mk_pexpr (PEtup [e]) $startpos $endpos }
| o=prefix_op_0 e=expr_ltt
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos(o) in
    mk_pexpr (PEapp (o, e)) $startpos $endpos }

expr_gtt:
| o=expr_lambda
  { let o = mk_pexpr o $startpos $endpos in
    fun e -> PEapp (o, e) }
| RETURN
  { let i = mk_id "" $endpos $endpos in
    let o = mk_pexpr (PEout i) $startpos $endpos in
    fun e -> PEapp (o, e) }
| OUT i=ident a=expr_args
  { let o = mk_pexpr (PEout i) $startpos $endpos(i) in
    fun e -> PEapp (mk_peapp $startpos o a, e) }
| o=expr_head a=expr_args
  { fun e -> PEapp (mk_peapp $startpos o a, e) }
| NOT
  { fun e -> PEnot e }
| o=prefix_op
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos in
    fun e -> PEapp (o, e) }
| o=prefix_op_0
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos in
    fun e -> PEapp (o, e) }

expr_lambda:
| FUN p=proto_signature e=fun_defn_body
  { PEfun (p, e) }
| REC i=proto_ident s=proto_signature e=fun_defn_body
  { PEfun ({ s with pp_ident = i }, e) }

expr_arg:
| e=expr_head   { e }
| qualifier LPAR OUT i=attrs(ident_nq) COLON o=ident RPAR
  { mk_pexpr (PEoutdef (i, o)) $startpos $endpos }
  (* TODO: warning if a qualifier is given *)

expr_head:
| q=qualid(uident)
  { mk_pexpr (PEident q) $startpos $endpos }
| q=qualid(lident) (*%prec below_COLON*)
  { mk_pexpr (PEident q) $startpos $endpos }
| q=qualid(lident_op)
  { mk_pexpr (PEident q) $startpos $endpos }
| c=literal
  { mk_pexpr (PEconst c) $startpos $endpos }
| TRUE
  { mk_pexpr PEtrue $startpos $endpos }
| FALSE
  { mk_pexpr PEfalse $startpos $endpos }
| o=prefix_op_0 e=expr_head
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos(o) in
    mk_pexpr (PEapp (o, e)) $startpos $endpos }
| e=expr_sub
  { mk_pexpr e $startpos $endpos }

expr_dot:
| q=qualid(lident)
  { mk_pexpr (PEident q) $startpos $endpos }
| o=prefix_op_0 e=expr_dot
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos(o) in
    mk_pexpr (PEapp (o, e)) $startpos $endpos }
| e=expr_sub
  { mk_pexpr e $startpos $endpos }

expr_sub:
| e=expr_dot DOT o=qualid(lident)
  { PEfield (e, o) }
| qualifier LPAR RPAR
  { PEtup [] }  (* TODO: warning if a qualifier is given *)
| q=qualifier LPAR e=expr_cast RPAR (* PEtup[e] breaks chains *)
  { match q with None -> PEtup [e] | Some q -> PEscope (q, e) }
| e=expr_head LSQB l=pair_list(qualid(lident), COLON, expr_line) RSQB
  { PEupdate (e, l) }
| e=expr_head LSQB l=semi_list(expr_line_or_half_slice) rb=rsqb
  { let i = mk_id rb $startpos($2) $endpos in
    let o = mk_pexpr (PEident (Qident i)) $startpos($2) $endpos in
    PEaccess (e, o, l) }

expr_line_or_half_slice:
| e=expr_line           { e }
| l=expr_tuple s=slice
  { mk_pexpr (PEslice (Some l, s, None)) $startpos $endpos }
| s=slice r=expr_tuple
  { mk_pexpr (PEslice (None, s, Some r)) $startpos $endpos }
| s=slice
  { mk_pexpr (PEslice (None, s, None)) $startpos $endpos }

slice:
| DOTDOT    { { sl_linc = true;  sl_rise = true;  sl_rexc = true } }
| s=SLICE   { s }

(* Type-cast expressions *)

expr_cast:
| e=expr_where                { e }
| e=expr_cast_lhs COLON t=ty
  { mk_pexpr (PEcast (e, PCtype t)) $startpos $endpos }

(* TODO: admit arbitrary exprs? *)
expr_cast_lhs:
| o=expr_head a=expr_args_only  { mk_peapp $startpos o a }
| a=attr e=expr_cast_lhs        { add_attr_pexpr e [a] }

(* Quantified variables *)

quant_prefix:
| v=quant_vars t=quant_trigs
  { { qq_vars=v; qq_trigs=t } }

quant_vars:
| binder_flags pat_var ty_cast COMMA quant_vars       { [] }
| proto_var proto_var+ ty_cast COMMA quant_vars       { [] }
| binder_flags pat_var ty_cast                        { [] }
| proto_var proto_var+ ty_cast                        { [] }

quant_trigs:
| LSQB l=separated_list(BAR, comma_list(expr)) RSQB   { l }
| (* epsilon *)                                       { [] }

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
| ANY p=pat_tuple EQUAL e=expr_seq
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
| e=expr
  { e }
(* TODO: elaborate
| expr WITH qualid(lident)
  { dummy_expr }
| expr WITH qualid(lident_op)
  { dummy_expr }
*)

(* Prototypes *)

prototype:
| i=proto_ident p=proto_param s=proto_signature
  { { s with pp_ident = i; pp_params = p::s.pp_params } }

proto_ident:
| i=attrs(lident_rich_nq)   { Some i }
| UNDERSCORE                { None }

proto_signature:
| p=proto_param* c=proto_cast s=proto_spec*
  { mk_pprot None p c s }

proto_param:
| p=pat_arg
  { PApat p }
| LPAR v=proto_var l=proto_var+ COLON t=ty s=pat_spec* RPAR
  { PAlist (v :: l, t, s) }
| LPAR v=proto_var COLON FUN s=proto_signature RPAR
  { PAfun { s with pp_ident = id_of_proto_var v } }
| LPAR i=attrs(lident_op_nq) COLON FUN s=proto_signature RPAR
  { PAfun { s with pp_ident = Some i } }
| LPAR p=pat_tuple EQUAL e=expr_where RPAR (* initial argument *)
  { PAinit (p, e) }
| LPAR i=attrs(lident_op_nq) EQUAL e=expr_where RPAR (* HO initial *)
  { PAinit (PPident i, e) }
| LPAR LET d=defn_list RPAR (* let-bindings *)
  { PAlet d }

proto_cast:
| RARROW LPAR c=comma_list(proto_var_cast) pat_as RPAR
  { PCbind c (* TODO: handle AS *) }
| RARROW t=ty_tuple         { PCtype t }
| RARROW                    { PCvoid }
| (* epsilon *)             { PCnone }

proto_var_cast:
| p=proto_var COLON t=ty    { (p, t) }

%inline proto_var:
| f=binder_flags p=pat_var
  { f @@ match p with None -> PPwild | Some i -> PPident i }

proto_spec:
| EXPECTS c=condition
  { PSexpects c }
| ENSURES c=condition
  { PSensures c }
| RETURNS e=expr_where
  { PSreturns e }
| REPLIES BAR? o=separated_nonempty_list(BAR, proto_outcome)
  { PSreplies o }
| REPLIES LSQB RSQB
  { PSreplies [] }
| VARIANT v=variant
  { PSvariant v }

proto_outcome:
| o=outcome RDARROW c=condition   { (o, c) }

(* Outcomes and patterns *)

outcome:
| l=separated_nonempty_list(BAR, outcome_single)  { POor l }

outcome_single:
| i=named_out p=proto_param* s=pat_spec*  { POnamed (i, p, s) }
| p=pat_line                              { POpat p }

named_out:
| OUT i=attrs(ident_nq)     { i }

pat_line:
| p=pat_tuple s=pat_spec*   { PPspec (p, s) }

pat_spec:
| WHEN c=condition          { PWwhen c }
| WITH l=defn_list          { PWwith l }
(* TODO: writes *)

pat_tuple:
| l=comma_list(pattern) pat_as
  { match l with [p] -> p | _ -> PPtup l (* TODO: handle AS *) }

pat_as:
| AS proto_var ty_cast    { PCunsupported }
| (* epsilon *)           { PCnone }

%inline pattern:
| f=binder_flags p=pat_app c=ty_cast
  { f @@ match c with None -> p | Some t -> PPcast (p, t) }

%inline pat_app:
| c=qualid(uident) a=pat_arg+   { PPapp (c, a) }
| p=pat_head                    { p }

pat_arg:
| f=binder_flags p=pat_head     { f p }

(* TODO: admit qualifiers *)
%inline pat_head:
| v=pat_var           { match v with Some i -> PPident i | None -> PPwild }
| i=qualid(uident)    { PPapp (i, []) }
| LPAR RPAR           { PPtup [] }
| LPAR l=separated_nonempty_list(BAR, pat_line) RPAR
  { match l with [p] -> p | _ -> PPor l }
| qualid(uident) LSQB pair_list(qualid(lident), COLON, pat_tuple) RSQB
  { PPunsupported }
(* type patterns (?)
| LCBR ty_tuple RCBR
  { PPunsupported }
*)

pat_var:
| i=attrs(lident_nq)  { Some i }
| UNDERSCORE          { None }

(* Type annotations *)

(*
%inline expr_ty_cast:
| COLON binder_flags ty       { PCunsupported }
| (* epsilon *)               { PCnone }
*)

%inline ty_cast:
| COLON t=ty                  { Some t }
| (* epsilon *)               { None }

ty:
| l=ty RARROW r=ty            { PTmap (l, r) }
| i=qualid(lident) l=ty_arg+  { PTapp (i, l) }
| t=ty_arg                    { t }

ty_arg:
| i=qualid(lident)            { PTapp (i, []) }
| v=quote_lident              { PTvar v }
| LPAR t=ty_tuple RPAR        { t }
| LPAR RPAR                   { PTtup [] }

ty_tuple:
| l=comma_list(ty_single)     { match l with [t] -> t | _ -> PTtup l }

ty_single:
| binder_flags t=ty           { t (* TODO: annotate with flags *) }

%inline binder_flags:
| AMP AT | AT AMP   { fun p -> PPghost (PPref p) }
| AMP               { fun p -> PPref p }
| AT                { fun p -> PPghost p }
| (* epsilon *)     { fun p -> p }

(* TODO: with nullable (question mark)
%inline binder_flags:
| AMP AT QM | AMP QM AT | QM AMP AT
| AT AMP QM | AT QM AMP | QM AT AMP   { () }
| AMP AT | AT AMP                     { () }
| AMP QM | QM AMP                     { () }
| AT  QM | QM AT                      { () }
| AMP                                 { () }
| AT                                  { () }
| QM                                  { () }
| (* epsilon *)                       { () }
*)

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

%inline qualifier:
| q=qualid(uident) DOT    { Some q }
| (* epsilon *)           { None   }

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
*)

%inline lident_rich_nq:
| lident_nq       { $1 }
| lident_op_nq    { $1 }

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
| X (*%prec below_COMMA*)     { [$1] } (* FIXME *)
| X COMMA comma_list(X)       { ($1) :: $3 }

semi_list(X):
| X ioption(SEMI)             { [$1] }
| X SEMI semi_list(X)         { ($1) :: $3 }

pair_list(L,E,R):
| L E R ioption(SEMI)         { [$1, $3] }
| L E R SEMI pair_list(L,E,R) { ($1, $3) :: $5 }
