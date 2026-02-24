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

let (>>) f g x = g (f x)

let floc s e = Loc.extract (s,e)

let add_attr_id id l = { id with id_ats = List.rev_append id.id_ats l }
let add_attr_pexpr e l = { e with pe_ats = List.rev_append e.pe_ats l }
let mk_id s b e = { id_str = s; id_ats = []; id_loc = floc b e }
let mk_pexpr d b e = { pe_desc = d; pe_loc = floc b e; pe_ats = [] }
let mk_pfun p e = { pf_proto = p; pf_body = e }
let mk_pproto i (p, c, s) =
  { pp_ident = i; pp_cast = c; pp_params = p; pp_spec = s }
let mk_ppghost p = PPghost p
let mk_ppref p = PPref p

let mk_poor p = function POor l -> POor (p :: l) | l -> POor [p; l]

let mk_peseq e l = (* FIXME: locs *)
  { l with pe_desc = match l.pe_desc with
    | PEseq l -> PEseq (e :: l)
    | _       -> PEseq [e; l] }

let mk_petup e l = (* FIXME: locs *)
  { l with pe_desc = match l.pe_desc with
    | PEtup l -> PEtup (e :: l)
    | _       -> PEtup [e; l] }

let dummy_expr =
  { pe_desc = PEunsupported; pe_loc = Loc.dummy_position; pe_ats = [] }

let core_ident_error = format_of_string
  "Symbol %s cannot be user-defined. User-defined symbols cannot use ' \
    before a letter. You can only use ' followed by _ or a number."

let bad_semi_error = format_of_string
  "This instruction cannot be followed by a semi-colon."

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

%token  ABSTRACT AND ANY AS ASSERT ASSUME
        DO ELSE END ENSURES EXISTS EXPECTS
        FALSE FUN FORALL IF IN INVARIANT
        LET MODULE NOT OUT
        REPLIES RETURN RETURNS
        SUB THEN TRUE TRY VARIANT
        WHEN WHERE WHILE WITH

%token  AMP AMPAMP AT
        BAR BARBAR
        COLON COMMA
        DOT DOTDOT
        EQDEF EQUAL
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
%nonassoc AND
%nonassoc below_BAR
%nonassoc BAR
%nonassoc below_SEMI below_ELSE
%nonassoc DOT ELSE SEMI
%nonassoc below_COMMA
%nonassoc COMMA
%nonassoc below_COLON
%nonassoc COLON         (* disambiguate { f : s } *)
%right LRARROW RARROW
%right BARBAR
%right AMPAMP
%nonassoc NOT
%left GTGT
%left OP4 EQUAL (*TILDE LT GT*)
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
| l=top_level_decl* EOF
  { l }
| l=coma_module+ EOF
  { l }

coma_module:
| MODULE i=attrs(uident_nq) d=top_level_decl* END
  { PDmod (i, d) }

top_level_decl:
| f=fun_decl
  { f }
| f=fun_defn
  { PDfun f }

fun_decl:
| ABSTRACT FUN p=prototype
  { PDabs p }

fun_defn:
| FUN l=fun_defn_list
  { l }

fun_defn_list:
| p=prototype EQDEF e=expr_seq AND l=fun_defn_list
  { mk_pfun p e :: l }
| f=fun_defn_single
  { [f] }

fun_defn_single:
| p=prototype EQDEF e=expr_where
  { mk_pfun p e }

let_defn:
| LET l=let_defn_list
  { fun e s f -> mk_pexpr (PEletin (l, e)) s f }

let_defn_list:
| o=outcome_eqdef e=expr_seq AND l=let_defn_list
  { (o, e) :: l }
| l=let_defn_single
  { [l] }

let_defn_single:
| o=outcome_eqdef e=expr_where
  { (o, e) }

(* Expressions *)

expr_where:
| e=expr_seq d=where_defn
  { if d = [] then e else mk_pexpr (PEwhere (e, d)) $startpos $endpos }

where_defn:
| WHERE l=fun_defn_list
  { l }
| %prec below_WHERE
  { [] }

expr_seq:
| p=expr_prefix e=expr_seq
  { p e $startpos $endpos }
| e=expr_tuple SEMI s=expr_seq
  { mk_peseq e s }
| e=expr_tuple %prec below_SEMI
  { e }

expr_line:
| e=expr_let_line
  { e }
| e=expr_tuple
  { e }

expr_let_line:
| p=expr_prefix e=expr_line %prec below_SEMI
  { p e $startpos $endpos }
| expr_prefix expr_line SEMI
  { Loc.errorm ~loc:(floc $startpos $endpos) bad_semi_error }

expr_prefix:
| d=preattrs(fun_defn) IN
  { fun e s f ->
      add_attr_pexpr (mk_pexpr (PEfunin (snd d, e)) s f) (fst d) }
| d=preattrs(let_defn) IN
  { fun e s f ->
      add_attr_pexpr ((snd d) e s f) (fst d) }
| a=preattrs(ASSERT) c=condition IN
  { fun e s f -> add_attr_pexpr (mk_pexpr (PEassert (c, e)) s f) (fst a) }
| a=preattrs(ASSUME) c=condition IN
  { fun e s f -> add_attr_pexpr (mk_pexpr (PEassume (c, e)) s f) (fst a) }

expr_tuple:
| e=expr_single COMMA l=expr_line
  { mk_petup e l }
| e=expr_single %prec below_COMMA
  { e }
| e=preattrs(separated_pair(qualifier, COLON, expr_seq))
  { let (a, (q, e)) = e in
    let e = match q with
      | None   -> e
      | Some q -> mk_pexpr (PEqual (q, e)) $startpos $endpos in
    add_attr_pexpr e a }

%inline expr_single:
| e=expr_cast
  { e }
| e=preattrs(expr_block) t=expr_ty_cast
  { add_attr_pexpr (mk_pexpr (PEcast (snd e, t)) $startpos $endpos) (fst e) }

%inline expr_cast:
| e=expr t=expr_ty_cast
  { mk_pexpr (PEcast (e, t)) $startpos $endpos }

expr_block:
| q=qualifier LCBR RCBR
  { let b = mk_pexpr (PEtup []) $startpos($2) $endpos in
    match q with
    | None   -> b
    | Some q -> mk_pexpr (PEqual (q, b)) $startpos $endpos }
| q=qualifier LCBR e=expr_where RCBR
  { match q with
    | None   -> e
    | Some i -> mk_pexpr (PEqual (i, e)) $startpos $endpos }

expr:
| IF c=condition THEN t=expr_line ELSE f=expr_line
  { mk_pexpr (PEif (c, t, f)) $startpos $endpos }
| IF c=condition THEN t=expr_line %prec below_ELSE
  { let f = mk_pexpr (PEtup []) $endpos $endpos in (* TODO: check *)
    mk_pexpr (PEif (c, t, f)) $startpos $endpos }
| WHILE c=condition s=loop_spec* DO e=expr_line
  { mk_pexpr (PEwhile (c, s, e)) $startpos $endpos }
| TRY e=expr_where WITH l=expr_with
  { mk_pexpr (PEtry (e, l)) $startpos $endpos }
| FORALL v=quant_vars DOT e=expr_line
  { mk_pexpr (PEforall (v, e)) $startpos $endpos }
| EXISTS v=quant_vars DOT e=expr_line
  { mk_pexpr (PEexists (v, e)) $startpos $endpos }
| RETURN e=expr_line
  { mk_pexpr (PEout (mk_id "" $endpos($1) $endpos($1), [e])) $startpos $endpos }
| OUT i=ident e=expr_args
  { mk_pexpr (PEout (i, e)) $startpos $endpos }
| e=expr_head a=expr_args
  { List.fold_left (fun e a -> mk_pexpr (PEapp (e, a)) $startpos $endpos) e a }
| e=expr_lambda
  { e }
| e=expr_ltt
  { e }
| expr GTGT attr* expr_gtt
  { dummy_expr }
| expr LRARROW expr_right
  { dummy_expr }
| expr RARROW expr_right
  { dummy_expr }
| expr AMPAMP expr_right
  { dummy_expr }
| expr BARBAR expr_right
  { dummy_expr }
| NOT expr_right
  { dummy_expr }
| l=expr o=infix_op_4 r=expr_right
  { let o = mk_pexpr (PEident (Qident o)) $startpos(o) $endpos(o) in
    let l = mk_pexpr (PEapp (o, l)) $startpos $endpos(o) in
    mk_pexpr (PEapp (l, r)) $startpos $endpos }
| l=expr o=infix_op_123 r=expr_right
  { let o = mk_pexpr (PEident (Qident o)) $startpos(o) $endpos(o) in
    let l = mk_pexpr (PEapp (o, l)) $startpos $endpos(o) in
    mk_pexpr (PEapp (l, r)) $startpos $endpos }
| o=prefix_op e=expr_right %prec above_infix
  { let o = mk_pexpr (PEident (Qident o)) $startpos $endpos(o) in
    mk_pexpr (PEapp (o, e)) $startpos $endpos }
| minus_numeral
  { dummy_expr }
| a=attr e=expr %prec above_infix
  { add_attr_pexpr e [a] }

expr_with:
| LSQB BAR? b=expr_branches RSQB
  { b }
| COLON? BAR? b=expr_branches
  { b }

expr_branches:
| o=outcome RDARROW e=expr_seq BAR l=expr_branches
  { (o, e) :: l }
| o=outcome RDARROW e=expr_seq %prec below_BAR
  { [o, e] }

%inline expr_right:
| e=expr_let_line
  { e }
| e=expr
  { e }

expr_args:
| e=expr_arg l=expr_args
  { e :: l }
| e=expr_ltt
  { [e] }
| (* epsilon *)
  { [] }

expr_ltt:
| prefix_op_0 expr_ltt
  { dummy_expr }
| qualifier LTLT expr_line
  { dummy_expr }

expr_gtt:
| expr_lambda
  { PEunsupported }
| RETURN
  { PEunsupported }
| OUT ident expr_args
  { PEunsupported }
| expr_head expr_args
  { PEunsupported }
| NOT
  { PEunsupported }
| prefix_op
  { PEunsupported }
| prefix_op_0
  { PEunsupported }

expr_lambda:
| SUB proto_signature EQDEF expr_where
  { dummy_expr }

expr_arg:
| e=expr_head
  { e }
| qualifier LCBR expr_outs RCBR
  { dummy_expr }

expr_head:
| qualid(uident)
  { dummy_expr }
| q=qualid(lident) %prec below_COLON
  { mk_pexpr (PEident q) $startpos $endpos }
| qualid(lident_op)
  { dummy_expr }
| c=literal
  { mk_pexpr (PEconst c) $startpos $endpos }
| TRUE
  { dummy_expr }
| FALSE
  { dummy_expr }
| prefix_op_0 expr_head
  { dummy_expr }
| e=expr_sub
  { e }

expr_dot:
| qualid(lident)
  { PEunsupported }
| prefix_op_0 expr_dot
  { PEunsupported }
| expr_sub
  { PEunsupported }

expr_sub:
| expr_dot DOT qualid(lident)
  { dummy_expr }
| qualifier LPAR RPAR
  { dummy_expr }
| q=qualifier LPAR e=expr_where RPAR
  { match q with
    | None -> e
    | Some q -> mk_pexpr (PEqual (q, e)) $startpos $endpos }
| qualifier LCBR expr_fields RCBR
  { dummy_expr }
(*
| qualifier LCBR expr WITH expr_fields RCBR
  { () }
*)
| expr_head LSQB expr_fields RSQB
  { dummy_expr }
| expr_head LSQB expr_updates rsqb
  { dummy_expr }
| expr_head LSQB expr rsqb
  { dummy_expr }
| expr_head LSQB expr DOTDOT expr rsqb
  { dummy_expr }
| expr_head LSQB expr DOTDOT rsqb
  { dummy_expr }
| expr_head LSQB DOTDOT expr rsqb
  { dummy_expr }

expr_fields:
| pair_list(qualid(lident), COLON, expr_line)
  { PEunsupported }

expr_updates:
| pair_list(expr, LARROW, expr_line)
  { PEunsupported }

expr_outs:
| pair_list(named_out, COLON, ident)
  { PEunsupported }
(* FIXME: EQDEF or RDARROW instead of COLON?
          Admit inside LPAR-RPAR? *)

(* Quantified variables *)

quant_vars:
| binder_flags pat_var ty_cast COMMA quant_vars
  { [] }
| proto_var proto_var+ ty_cast COMMA quant_vars
  { [] }
| binder_flags pat_var ty_cast quant_suffix*
  { [] }
| proto_var proto_var+ ty_cast quant_suffix*
  { [] }

quant_suffix:
| LSQB separated_list(BAR, comma_list(expr_cast)) RSQB
  { PEunsupported }
| LCBR expr_where RCBR (* domain *)
  { PEunsupported }

(* Conditions for "if", "while", "when" *)

condition:
| expr_prefix condition
  { PBunsupported }
| expr_tuple SEMI condition
  { PBunsupported }
| condition_single AND condition
  { PBunsupported }
| c=condition_single
  { c }
| DOTDOT
  { PBunsupported }

condition_single:
| c=expr_tuple
  { PBexpr c }
| preattrs(ANY) outcome_eqdef expr_seq
  { PBunsupported }
| preattrs(ANY) quant_vars DOT expr_line
  { PBunsupported }

(* Loop invariants and variants *)

loop_spec:
| INVARIANT condition
  { PSunsupported }
| VARIANT v=variant
  { PSvariant v }

variant:
| l=comma_list(variant_single)
  { mk_pexpr (PEtup l) $startpos $endpos }
| LCBR l=comma_list(variant_single) RCBR
  { mk_pexpr (PEtup l) $startpos $endpos }

variant_single:
| e=expr_cast
  { e }
| expr_cast WITH qualid(lident)
  { dummy_expr }
| expr_cast WITH qualid(lident_op)
  { dummy_expr }

(* Prototypes *)

prototype:
| i=attrs(lident_rich_nq) s=proto_signature
  { mk_pproto i s }

proto_signature:
| p=proto_param* c=proto_cast? s=proto_spec*
  { (p, Option.value c ~default:PCnone, s) }

proto_param:
| p=pat_arg
  { PApat p }
| q=qualifier LPAR v=proto_var l=proto_var+ COLON t=ty s=pat_spec* RPAR
  { let p = PAtup (v :: l, t, s) in
    match q with None -> p | Some q -> PAqual (q, p) }
| q=qualifier LPAR l=let_defn_single RPAR (* initial argument *)
  { let (o, e) = l in let p = PAinit (o, e) in
    match q with None -> p | Some q -> PAqual (q, p) }
| qualifier LPAR LET let_defn_list RPAR (* let-bindings *)
  { PAunsupported }
| qualifier LPAR FUN prototype RPAR (* HO parameter *)
  { PAunsupported }
| qualifier LPAR FUN fun_defn_single RPAR (* initial HO argument *)
  { PAunsupported }

proto_cast:
| COLON t=ty_tuple
  { PCtype t }
| COLON qualifier LPAR c=comma_list(proto_var_cast) pat_as RPAR
  { PCbind c }

proto_var_cast:
| p=proto_var COLON t=ty
  { (p, t) }

proto_var:
| f=binder_flags p=pat_var
  { f @@ match p with None -> PPwild | Some i -> PPident i }

proto_spec:
| EXPECTS c=condition
  { PSexpects c }
| ENSURES c=condition
  { PSensures c }
| RETURNS expr_where
  { PSunsupported }
| REPLIES LSQB BAR? proto_outcome RSQB
  { PSunsupported }
| REPLIES COLON? BAR? proto_outcome
  { PSunsupported }
| VARIANT v=variant
  { PSvariant v }

proto_outcome:
| outcome RDARROW condition BAR proto_outcome
  { POunsupported }
| outcome RDARROW condition
  { POunsupported }
| outcome
  { POunsupported }

(* Outcomes and patterns *)

outcome:
| l=separated_nonempty_list(BAR, outcome_line)
  { POor l }

outcome_eqdef:
| o=outcome_line BAR l=outcome_eqdef
  { mk_poor o l }
| o=outcome_line EQDEF
  { o }
| named_out proto_param* EQUAL
  { POunsupported }
| pat_tuple EQUAL
  { POunsupported }

%inline outcome_line:
| i=named_out p=proto_param* s=pat_spec*
  { POnamed (i, p, s) }
| p=pat_line
  { POpat p }

named_out:
| OUT i=attrs(ident_nq)
  { i }

pat_line:
| p=pat_tuple s=pat_spec*
  { PPspec (p, s) }

pat_spec:
| WHEN c=condition
  { PWwhen c }
| WITH l=let_defn_list
  { PWwith l }
(* TODO: writes *)

pat_tuple:
| l=comma_list(pattern) pat_as
  { match l with [p] -> p | _ -> PPtup l (* TODO: annotate with cast *) }

pat_as:
| AS proto_var ty_cast
  { PCunsupported }
| (* epsilon *)
  { PCnone }

%inline pattern:
| f=binder_flags p=pat_app c=ty_cast
  { f @@ match c with None -> p | Some t -> PPcast (p, t) }

%inline pat_app:
| c=qualid(uident) a=pat_arg+
  { PPapp (c, a) }
| p=pat_head
  { p }

pat_arg:
| f=binder_flags p=pat_head
  { f p }

%inline pat_head:
| v=pat_var
  { match v with Some i -> PPident i | None -> PPwild }
| i=qualid(uident)
  { PPapp (i, []) }
| q=qualifier p=pat_block
  { match q with None -> p | Some q -> PPqual (q, p) }

pat_var:
| i=attrs(lident_nq)
  { Some i }
| UNDERSCORE
  { None }

pat_block:
| LPAR RPAR
  { PPtup [] }
| LPAR l=separated_nonempty_list(BAR, pat_line) RPAR
  { match l with [p] -> p | _ -> PPor l }
| LCBR pair_list(qualid(lident), COLON, pat_tuple) RCBR
  { PPunsupported }
| LCBR ty_tuple RCBR
  { PPunsupported }

(* Type annotations *)

%inline expr_ty_cast:
| COLON binder_flags ty
  { PCunsupported }
| (* epsilon *)
  { PCnone }

%inline ty_cast:
| COLON t=ty
  { Some t }
| (* epsilon *)
  { None }

ty:
| l=ty RARROW r=ty
  { PTmap (l, r) }
| qualid(lident) ty_arg+
  { PTunsupported }
| t=ty_arg
  { t }

ty_arg:
| i=qualid(lident)
  { PTapp (i, []) }
| quote_lident
  { PTunsupported }
| qualifier LPAR ty_tuple RPAR
  { PTunsupported }
| qualifier LPAR RPAR
  { PTunsupported }

ty_tuple:
| l=comma_list(ty_single)
  { PTtup l }

ty_single:
| binder_flags t=ty
  { t (* TODO: annotate with flags *) }

%inline binder_flags:
| AMP AT | AT AMP   { mk_ppghost >> mk_ppref }
| AMP               { mk_ppref }
| AT                { mk_ppghost }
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

lident_rich_nq:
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

pair_list(L,E,R):
| L E R ioption(SEMI)         { [$1, $3] }
| L E R SEMI pair_list(L,E,R) { ($1, $3) :: $5 }
