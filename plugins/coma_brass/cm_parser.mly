(********************************************************************)
(*                                                                  *)
(*  The Why3 Verification Platform   /   The Why3 Development Team  *)
(*  Copyright 2010-2024 --  Inria - CNRS - Paris-Saclay University  *)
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
%token <string> RPAR_QUOTE (* )'spec *)
%token <string> RPAR_USCORE (* )_spec *)

%token  AND AS DO ELSE END ENSURES
        FALSE FUN IF IN LET
        MODULE NOT (*OR*) OUT
        REC REQUIRES THEN TRY TRUE
        WHEN WHERE WHILE WITH

%token  AMP AMPAMP AT
        BAR BARBAR
        COLON COMMA
        DOT
        EQDEF EQUAL
        GTGT
        (*LARROW*) LCBR LPAR LRARROW LTLT
        MINUS
        (*QSIGN*)
        RARROW RCBR RDARROW RPAR
        SEMICOLON
        UNDERSCORE

%token EOF

%nonassoc below_SEMI below_ELSE
%nonassoc DOT ELSE SEMICOLON
%nonassoc below_COMMA
%nonassoc COMMA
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
(* %nonassoc LSQB *)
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
| fun_decl { () }

fun_defn:
| fun_rec defns(prototype_eqdef)
  { () }

%inline fun_rec:
| FUN   { false }
| REC   { true  }

fun_decl:
| FUN prototype
  { () }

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
| expr_seq
  { () }
| expr_seq WHERE defns(prototype_eqdef)
  { () }

expr_seq:
| fun_defn IN expr_seq
  { () }
| let_defn IN expr_seq
  { () }
| expr_line SEMICOLON expr_seq
  { () }
| expr_line %prec below_SEMI
  { () }

expr_line:
| expr_single COMMA expr_line
  { () }
| expr_single COMMA
  { () }
| expr_single %prec below_COMMA
  { () }
| expr_ltt(expr_seq)
  { () }

expr_single:
| IF conditions THEN expr_line ELSE expr_line
  { () }
| IF conditions THEN expr_line %prec below_ELSE
  { () }
| WHILE conditions DO expr_line
  { () }
| TRY expr_seq_where WITH
  LCBR BAR? pair_list(BAR, outcome, RDARROW, expr_seq_where) RCBR
  { () }
| OUT ident expr_args
  { () }
| expr_head expr_args
  { () }
| expr_single LRARROW expr_right
  { () }
| expr_single RARROW expr_right
  { () }
| expr_single AMPAMP expr_right
  { () }
| expr_single BARBAR expr_right
  { () }
| NOT expr_right
  { () }
| expr_single infix_op_4 expr_right
  { () }
| expr_single infix_op_123 expr_right
  { () }
| prefix_op expr_right %prec above_infix
  { () }
| prefix_op_0 expr_ltt_arg
  { () }
| minus_numeral
  { () }
| attr expr_single %prec above_infix
  { () }
| expr_single GTGT attr* OUT ident expr_args
  { () }
| expr_single GTGT attr* expr_head expr_args
  { () }
| expr_single GTGT attr* NOT
  { () }
| expr_single GTGT attr* prefix_op
  { () }
| expr_single GTGT attr* prefix_op_0
  { () }

%inline expr_right:
| expr_single
  { () }
| expr_ltt(expr_line)
  { () }

expr_ltt(E):
| attr expr_ltt(E)
  { () }
| qualifier LTLT E
  { () }

expr_args:
| expr_arg expr_args
  { () }
| expr_ltt_arg
  { () }
| (* epsilon *)
  { () }

expr_ltt_arg:
| prefix_op_0 expr_ltt_arg
  { () }
| qualifier LTLT expr_line
  { () }

(* TODO/FIXME: named arguments, including OUT *)
expr_arg:
| expr_head
  { () }
| qualifier LPAR fun_defn RPAR
  { () }
| qualifier LPAR let_defn RPAR
  { () }

expr_head:
| qualid_rich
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
| lqualid
  { () }
| prefix_op_0 expr_dot
  { () }
| expr_sub
  { () }

expr_sub:
| expr_dot DOT lqualid
  { () }
| qualifier expr_block
  { () }

expr_block:
| LPAR expr_single COLON ty RPAR
  { () }
| LPAR expr_seq_where AS BAR? outcome RPAR
  { () }
| LPAR expr_seq_where RPAR
  { () }
| LPAR RPAR
  { () }
| LCBR expr_seq_where AS BAR? outcome RCBR
  { () }
| LCBR expr_seq_where RCBR
  { () }
| LCBR RCBR
  { () }
| LCBR expr_fields RCBR
  { () }
| LCBR expr_single WITH expr_fields RCBR
  { () }

expr_fields:
| pair_list(SEMICOLON, lqualid, COLON, expr_line)
  { () }

(* Conditions for "if", "while", "when" *)

conditions:
| condition_single AND conditions
  { () }
| condition_single
  { () }

condition_single:
| expr_line
  { () }
| LET outcome_eqdef expr_seq
  { () }
| qualifier LCBR let_defn RCBR
  { () }
| qualifier LPAR let_defn RPAR
  { () }

(* Prototypes, outcome, and patterns *)

prototype_eqdef:
| attrs(lident_rich_nq) proto_param* proto_spec* COLON BAR? outcome_eqdef
  { () }
| attrs(lident_rich_nq) proto_param* proto_spec* EQDEF
  { () }
| attrs(lident_rich_nq) proto_param* EQUAL
  { () }

prototype:
| attrs(lident_rich_nq) proto_param* proto_spec* COLON BAR? outcome
  { () }
| attrs(lident_rich_nq) proto_param* proto_spec*
  { () }

proto_param:
| pat_arg
  { () }
| LPAR pat_var pat_var+ COLON ty RPAR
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

outcome_eqdef:
| outcome_single BAR outcome_eqdef
  { () }
| outcome_single EQDEF
  { () }
| OUT attrs(ident_nq) proto_param* EQUAL
  { () }
| pat_as EQUAL
  { () }

outcome:
| outcome_single BAR outcome
  { () }
| outcome_single
  { () }

outcome_single:
| OUT attrs(ident_nq) proto_param* proto_spec*
  { () }
| pat_line
  { () }

pat_line:
| pat_as proto_spec*
  { () }

pat_as:
| pat_tuple AS pat_var COLON ty
  { () }
| pat_tuple AS pat_var
  { () }
| pat_tuple
  { () }

pat_tuple:
| pat_single COMMA separated_list(COMMA, pat_single)
  { () }
| pat_single
  { () }

pat_single:
| pat_app COLON ty
  { () }
| pat_app
  { () }

pat_app:
| uqualid pat_arg+
  { () }
| pat_arg
  { () }

pat_arg:
| UNDERSCORE
  { () }
| pat_var
  { () }
| uqualid
  { () }
| qualifier pat_block
  { () }

pat_var:
| binder_flags attrs(lident_nq)
  { () }

pat_block:
| LPAR separated_nonempty_list(BAR, pat_line) RPAR
  { () }
| LPAR RPAR
  { () }
| LCBR pat_fields RCBR
  { () }

pat_fields:
| pair_list(SEMICOLON, lqualid, COLON, pat_tuple)
  { () }

(* Type annotations *)

ty:
| ty RARROW ty
  { () }
| lqualid ty_arg+
  { () }
| ty_arg
  { () }

ty_arg:
| lqualid
  { () }
| quote_lident
  { () }
| qualifier ty_block
  { () }

ty_block:
| LPAR ty_single COMMA separated_list(COMMA, ty_single) RPAR
  { () }
| LPAR ty_single RPAR
  { () }
| LPAR RPAR
  { () }

ty_single:
| binder_flags ty
  { () }

binder_flags:
| AMP AT | AT AMP   { () }
| AMP               { () }
| AT                { () }
| (* epsilon *)     { () }

(* TODO: with nullable
binder_flags:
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

(*
qualid:
| ident                   { Qident $1 }
| uqualid DOT ident       { Qdot ($1, $3) }
*)

qualid_rich:
| ident_rich              { Qident $1 }
| uqualid DOT ident_rich  { Qdot ($1, $3) }

(*
lqualid_rich:
| lident_rich             { Qident $1 }
| uqualid DOT lident_rich { Qdot ($1, $3) }
*)

lqualid:
| lident                  { Qident $1 }
| uqualid DOT lident      { Qdot ($1, $3) }

uqualid:
| uident                  { Qident $1 }
| uqualid DOT uident      { Qdot ($1, $3) }

(*
tqualid:
| uident                  { Qident $1 }
| squalid DOT uident      { Qdot ($1, $3) }

squalid:
| sident                  { Qident $1 }
| squalid DOT sident      { Qdot ($1, $3) }
*)

%inline qualifier:
| uqualid DOT
  { () }
| (* epsilon *)
  { () }

(* Idents *)

ident:
| uident          { $1 }
| lident          { $1 }

ident_rich:
| uident          { $1 }
| lident_rich     { $1 }

lident_rich:
| lident          { $1 }
| lident_op       { $1 }

lident:
| LIDENT          { mk_id $1 $startpos $endpos }
| CORE_LIDENT     { mk_id $1 $startpos $endpos }

uident:
| UIDENT          { mk_id $1 $startpos $endpos }
| CORE_UIDENT     { mk_id $1 $startpos $endpos }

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
(*
| LSQB rsqb                     { Ident.op_get $2 }
| LSQB rsqb LARROW              { Ident.op_set $2 }
| LSQB LARROW rsqb              { Ident.op_update $3 }
| LSQB DOTDOT rsqb              { Ident.op_cut $3 }
| LSQB UNDERSCORE DOTDOT rsqb   { Ident.op_rcut $4 }
| LSQB DOTDOT UNDERSCORE rsqb   { Ident.op_lcut $4 }

rsqb:
| RSQB        { "" }
| RSQB_QUOTE  { $1 }
*)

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

pair_list(A,L,E,R):
| L E R ioption(A)            { [$1, $3] }
| L E R A pair_list(A,L,E,R)  { ($1, $3) :: $5 }
