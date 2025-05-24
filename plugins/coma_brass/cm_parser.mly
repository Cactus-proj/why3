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

let floc s e = Loc.extract (s,e)

let add_attr id l = { id with id_ats = List.rev_append id.id_ats l }
let mk_id s b e = { id_str = s; id_ats = []; id_loc = floc b e }

let core_ident_error = format_of_string
  "Symbol %s cannot be user-defined. User-defined symbols cannot use ' \
    before a letter. You can only use ' followed by _ or a number."

let naked_try_error = format_of_string
  "Multi-branch `try-with' instructions must use brackets after `with'."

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

%token  AND AS DO ELSE END ENSURES
        FALSE FUN IF IN LAMBDA LET
        MODULE NOT OUT
        REC REQUIRES RETURN
        THEN TRUE TRY
        WHEN WHERE WHILE WITH

%token  AMP AMPAMP AT
        BAR BARBAR
        COLON COMMA
        DOT DOTDOT
        EQDEF EQUAL
        GTGT
        LARROW LCBR LPAR LRARROW LSQB LTLT
        MINUS
        (*QSIGN*)
        RARROW RCBR RDARROW RPAR RSQB
        SEMI
        UNDERSCORE

%token EOF

%nonassoc below_BAR
%nonassoc BAR
%nonassoc below_SEMI below_ELSE
%nonassoc DOT ELSE SEMI
%nonassoc below_COMMA
%nonassoc COMMA
%nonassoc FUN REC (*LET*)  (* disambiguate xx,fun on top-level *)
%nonassoc below_COLON
%nonassoc COLON
%right LRARROW RARROW
%right BARBAR
%right AMPAMP
%nonassoc NOT
%left GTGT
%left OP4 EQUAL (* LTGT LT GT *)
%left OP3 MINUS
%left OP2
%left OP1
%nonassoc above_infix
%nonassoc INTEGER REAL (* stronger than MINUS *)
%nonassoc LSQB
%nonassoc OP0

%start <unit> top_level

%%

top_level:
| top_level_decl* EOF
  { () }
| coma_module+ EOF
  { () }

coma_module:
| MODULE attrs(uident_nq) top_level_decl* END
  { () }

top_level_decl:
| fun_defn { () }
(*
| fun_decl { () }
*)

fun_defn:
| fun_rec defns(prototype_eqdef)
  { () }

%inline fun_rec:
| FUN   { false }
| REC   { true  }

(*
fun_decl:
| FUN prototype
  { () }
*)

let_defn:
| LET defns(outcome_eqdef)
  { () }

defns(X):
| X expr_seq AND defns(X)
  { () }
| X expr_seq_where
  { () }

(* Expressions *)

expr_seq_where:
| expr_seq WHERE defns(prototype_eqdef)
  { () }
| expr_seq
  { () }

expr_seq:
| expr_def_seq
  { () }
| expr_tuple SEMI expr_seq
  { () }
| expr_tuple %prec below_SEMI
  { () }

expr_def_seq:
| fun_defn IN expr_seq
  { () }
| let_defn IN expr_seq
  { () }
| attr expr_def_seq
  { () }

expr_line:
| expr_def_line
  { () }
| expr_tuple
  { () }

expr_def_line:
| fun_defn IN expr_line %prec below_SEMI
  { () }
| let_defn IN expr_line %prec below_SEMI
  { () }
| fun_defn IN expr_line SEMI
  { Loc.errorm ~loc:(floc $startpos $endpos) bad_semi_error }
| let_defn IN expr_line SEMI
  { Loc.errorm ~loc:(floc $startpos $endpos) bad_semi_error }
| attr expr_def_line
  { () }

expr_tuple:
| expr_cast COMMA expr_line
  { () }
| expr_cast COMMA
  { () }
| expr_cast %prec below_COMMA
  { () }
| expr_qualify(COLON, expr_seq, none)
  { () }

%inline expr_cast:
| expr_or_block ty_cast
  { () }

%inline expr_or_block:
| expr
  { () }
| expr_qualify(LCBR, expr_block, RCBR)
  { () }

expr_qualify(L,E,R):
| qualifier L E R
  { () }
| attr expr_qualify(L,E,R)
  { () }

expr:
| IF conditions THEN expr_line ELSE expr_line
  { () }
| IF conditions THEN expr_line %prec below_ELSE
  { () }
| WHILE conditions DO expr_line
  { () }
| TRY expr_seq_where WITH LSQB BAR? expr_branches RSQB
  { () }
| TRY expr_seq_where WITH BAR? outcome RDARROW expr_seq %prec below_BAR
  { () }
| TRY expr_seq_where WITH BAR? outcome RDARROW expr_seq BAR
  { Loc.errorm ~loc:(floc $startpos $endpos) naked_try_error }
| LAMBDA proto_param* proto_tail RDARROW expr_seq
  { () }
| RETURN expr_args
  { () }
| OUT ident expr_args
  { () }
| expr_head expr_args
  { () }
| expr LRARROW expr_right
  { () }
| expr RARROW expr_right
  { () }
| expr AMPAMP expr_right
  { () }
| expr BARBAR expr_right
  { () }
| NOT expr_right
  { () }
| expr infix_op_4 expr_right
  { () }
| expr infix_op_123 expr_right
  { () }
| prefix_op expr_right %prec above_infix
  { () }
| prefix_op_0 expr_ltt_arg
  { () }
| minus_numeral
  { () }
| attr expr %prec above_infix
  { () }
| expr GTGT attr* RETURN expr_args
  { () }
| expr GTGT attr* OUT ident expr_args
  { () }
| expr GTGT attr* expr_head expr_args
  { () }
| expr GTGT attr* NOT
  { () }
| expr GTGT attr* prefix_op
  { () }
| expr GTGT attr* prefix_op_0
  { () }

expr_branches:
| pair_list(outcome, RDARROW, expr_seq, BAR)
  { $1 }

expr_args:
| expr_arg expr_args
  { () }
| expr_ltt_arg
  { () }
| (* epsilon *)
  { () }

%inline expr_right:
| expr
  { () }
| expr_def_line
  { () }
| expr_qualify(LTLT, expr_line, none)
  { () }

expr_ltt_arg:
| prefix_op_0 expr_ltt_arg
  { () }
| qualifier LTLT expr_line
  { () }

expr_arg:
| expr_head
  { () }
| qualifier LCBR expr_outs RCBR
  { () }

expr_head:
| qualid(uident)
  { () }
| qualid(lident) %prec below_COLON
  { () }
| qualid(lident_op)
  { () }
| literal
  { () }
| TRUE
  { () }
| FALSE
  { () }
| prefix_op_0 expr_head
  { () }
| expr_sub
  { () }

expr_dot:
| qualid(lident)
  { () }
| prefix_op_0 expr_dot
  { () }
| expr_sub
  { () }

expr_sub:
| expr_dot DOT qualid(lident)
  { () }
| qualifier LPAR expr_block RPAR
  { () }
| qualifier LPAR fun_defn RPAR
  { () }
| qualifier LCBR expr_fields RCBR
  { () }
| expr_head LSQB expr_fields RSQB
  { () }
| expr_head LSQB expr_updates rsqb
  { () }
| expr_head LSQB expr rsqb
  { () }
| expr_head LSQB expr DOTDOT expr rsqb
  { () }
| expr_head LSQB expr DOTDOT rsqb
  { () }
| expr_head LSQB DOTDOT expr rsqb
  { () }

expr_outs:
| pair_list(preceded(OUT,attrs(ident_nq)), COLON, ident, SEMI)
  { () }

expr_fields:
| pair_list(qualid(lident), COLON, expr_line, SEMI)
  { () }

expr_updates:
| pair_list(expr, LARROW, expr_line, SEMI)
  { () }

expr_block:
(*
| expr_seq proto_cast
  { () }
| expr_seq_where proto_spec* proto_cast proto_spec* BAR expr_branches
  { () }
| expr_seq_where proto_spec* BAR expr_branches
  { () }
*)
| expr_seq_where (*proto_tail*)
  { () }
| (* epsilon *)
  { () }

(* Conditions for "if", "while", "when" *)

conditions:
| condition_single AND conditions
  { () }
| condition_single
  { () }

condition_single:
| expr_tuple
  { () }
| LET outcome_eqdef expr_seq
  { () }
| qualifier LCBR let_defn RCBR
  { () }
| qualifier LPAR let_defn RPAR
  { () }

(* Prototypes, outcome, and patterns *)

prototype:
| attrs(lident_rich_nq) proto_param* proto_tail
  { () }

prototype_eqdef:
| attrs(lident_rich_nq) proto_param* proto_tail_eqdef
  { () }

proto_param:
| pat_arg
  { () }
| LPAR proto_var proto_var+ COLON ty RPAR
  { () }
| LPAR proto_var EQDEF expr_seq_where RPAR
  { () }
| LPAR proto_var EQUAL expr_seq_where RPAR
  { () }
| LPAR FUN prototype RPAR
  { () }

proto_tail:
| proto_spec* proto_cast proto_outcome
  { () }
| proto_outcome
  { () }

proto_tail_eqdef:
| proto_spec* proto_cast proto_outcome_eqdef
  { () }
| proto_outcome_eqdef
  { () }
| proto_spec* proto_cast EQUAL
  { () }
| EQUAL
  { () }

proto_cast:
| COLON ty_tuple
  { () }
| COLON LPAR pair_list(proto_var, COLON, ty, COMMA) RPAR
  { () }

proto_var:
| binder_flags pat_var
  { () }

proto_spec:
| WHEN conditions
  { () }
| WITH defns(outcome_eqdef)
  { () }
| REQUIRES separated_nonempty_list(AND, expr_seq)
  { () }
| ENSURES separated_nonempty_list(AND, expr_seq)
  { () }

proto_outcome:
| proto_spec* BAR outcome
  { () }
| proto_spec*
  { () }

proto_outcome_eqdef:
| proto_spec* BAR outcome_eqdef
  { () }
| proto_spec* EQDEF
  { () }

outcome:
| separated_nonempty_list(BAR, outcome_line)
  { $1 }

outcome_eqdef:
| outcome_line BAR outcome_eqdef
  { () }
| outcome_line EQDEF
  { () }
| OUT attrs(ident_nq) proto_param* EQUAL
  { () }
| pat_tuple EQUAL
  { () }

outcome_line:
| OUT attrs(ident_nq) proto_param* proto_spec*
  { () }
| pat_line
  { () }

pat_line:
| pat_tuple proto_spec*
  { () }

pat_tuple:
| comma_list(pattern) AS proto_var ty_cast
  { () }
| comma_list(pattern)
  { () }

pattern:
| binder_flags pat_app ty_cast
  { () }

pat_app:
| qualid(uident) pat_arg+
  { () }
| pat_head
  { () }

pat_arg:
| binder_flags pat_head
  { () }

pat_head:
| pat_var
  { () }
| qualid(uident)
  { () }
| qualifier pat_block
  { () }

pat_var:
| attrs(lident_nq)
  { () }
| UNDERSCORE
  { () }

pat_block:
| LPAR separated_list(BAR, pat_line) RPAR
  { () }
| LCBR pair_list(qualid(lident), COLON, pat_tuple, SEMI) RCBR
  { () }
| LCBR ty_tuple RCBR
  { () }

(* Type annotations *)

%inline ty_cast:
| COLON ty
  { () }
| (* epsilon *)
  { () }

ty:
| ty RARROW ty
  { () }
| qualid(lident) ty_arg+
  { () }
| ty_arg
  { () }

ty_arg:
| qualid(lident)
  { () }
| quote_lident
  { () }
| qualifier LPAR ty_tuple RPAR
  { () }
| qualifier LPAR RPAR
  { () }

ty_tuple:
| comma_list(ty_single)
  { () }

ty_single:
| binder_flags ty
  { () }

%inline binder_flags:
| AMP AT | AT AMP   { () }
| AMP               { () }
| AT                { () }
| (* epsilon *)     { () }

(* TODO: with nullable
%inline binder_flags:
| AMP AT QSIGN | AMP QSIGN AT | QSIGN AMP AT
| AT AMP QSIGN | AT QSIGN AMP | QSIGN AT AMP    { () }
| AMP AT | AT AMP                               { () }
| AMP QSIGN | QSIGN AMP                         { () }
| AT QSIGN | QSIGN AT                           { () }
| AMP                                           { () }
| AT                                            { () }
| QSIGN                                         { () }
| (* epsilon *)                                 { () }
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
| qualid(uident) DOT      { () }
| (* epsilon *)           { () }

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

op_symbol:  OP1 | OP2 | OP3 | OP4   { $1 }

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

(* Attributes and position markers *)

attrs(X):   X attr* { add_attr $1 $2 }

attr:
| ATTRIBUTE { ATstr (Ident.create_attribute $1) }
| POSITION  { ATpos $1 }

(* Lists and options *)

comma_list(X):
| X (*%prec below_COMMA*)     { [$1] } (* FIXME *)
| X COMMA                     { [$1] } (* FIXME *)
| X COMMA comma_list(X)       { ($1) :: $3 }

pair_list(L,E,R,A):
| L E R ioption(A)            { [$1, $3] }
| L E R A pair_list(L,E,R,A)  { ($1, $3) :: $5 }

none: { () }
