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
        DO ELSE END ENSURES EXISTS
        FALSE FUN FORALL IF IN INVARIANT
        LET
        MODULE NOT OUT
        REPLIES REQUIRES RETURN RETURNS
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
| fun_decl
  { () }
| fun_defn
  { () }

fun_decl:
| ABSTRACT FUN prototype
  { () }

fun_defn:
| FUN fun_defn_list
  { () }

fun_defn_list:
| prototype EQDEF expr_seq AND fun_defn_list
  { () }
| fun_defn_single
  { () }

fun_defn_single:
| prototype EQDEF expr_where
  { () }

let_defn:
| LET let_defn_list
  { () }

let_defn_list:
| outcome_eqdef expr_seq AND let_defn_list
  { () }
| let_defn_single
  { () }

let_defn_single:
| outcome_eqdef expr_where
  { () }

(* Expressions *)

expr_where:
| expr_seq where_defn
  { () }

where_defn:
| WHERE fun_defn_list
  { () }
| %prec below_WHERE
  { () }

expr_seq:
| expr_prefix expr_seq
  { () }
| expr_tuple SEMI expr_seq
  { () }
| expr_tuple %prec below_SEMI
  { () }

expr_line:
| expr_let_line
  { () }
| expr_tuple
  { () }

expr_let_line:
| expr_prefix expr_line %prec below_SEMI
  { () }
| expr_prefix expr_line SEMI
  { Loc.errorm ~loc:(floc $startpos $endpos) bad_semi_error }

expr_prefix:
| preattrs(fun_defn) IN
  { () }
| preattrs(let_defn) IN
  { () }
| preattrs(ASSERT) condition IN
  { () }
| preattrs(ASSUME) condition IN
  { () }

expr_tuple:
| expr_single COMMA expr_line
  { () }
| expr_single %prec below_COMMA
  { () }
| preattrs(separated_pair(qualifier, COLON, expr_seq))
  { () }

%inline expr_single:
| expr_cast
  { () }
| preattrs(expr_block) expr_ty_cast
  { () }

%inline expr_cast:
| expr expr_ty_cast
  { () }

expr_block:
| qualifier LCBR RCBR
  { () }
| qualifier LCBR expr_where RCBR
  { () }

expr:
| IF condition THEN expr_line ELSE expr_line
  { () }
| IF condition THEN expr_line %prec below_ELSE
  { () }
| WHILE condition loop_spec* DO expr_line
  { () }
| TRY expr_where WITH expr_with
  { () }
| FORALL quant_vars DOT expr_line
  { () }
| EXISTS quant_vars DOT expr_line
  { () }
| RETURN expr_line
  { () }
| OUT ident expr_args
  { () }
| expr_head expr_args
  { () }
| expr_lambda
  { () }
| expr_ltt
  { () }
| expr GTGT attr* expr_gtt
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
| minus_numeral
  { () }
| attr expr %prec above_infix
  { () }

expr_with:
| LSQB BAR? expr_branches RSQB
  { () }
| COLON? BAR? expr_branches
  { () }

expr_branches:
| outcome RDARROW expr_seq BAR expr_branches
  { }
| outcome RDARROW expr_seq %prec below_BAR
  { }

%inline expr_right:
| expr_let_line
  { () }
| expr
  { () }

expr_args:
| expr_arg expr_args
  { () }
| expr_ltt
  { () }
| (* epsilon *)
  { () }

expr_ltt:
| prefix_op_0 expr_ltt
  { () }
| qualifier LTLT expr_line
  { () }

expr_gtt:
| expr_lambda
  { () }
| RETURN
  { () }
| OUT ident expr_args
  { () }
| expr_head expr_args
  { () }
| NOT
  { () }
| prefix_op
  { () }
| prefix_op_0
  { () }

expr_lambda:
| SUB proto_signature EQDEF expr_where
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
| qualifier LPAR RPAR
  { () }
| qualifier LPAR expr_where RPAR
  { () }
| qualifier LCBR expr_fields RCBR
  { () }
(*
| qualifier LCBR expr WITH expr_fields RCBR
  { () }
*)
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

expr_fields:
| pair_list(qualid(lident), COLON, expr_line)
  { () }

expr_updates:
| pair_list(expr, LARROW, expr_line)
  { () }

expr_outs:
| pair_list(named_out, COLON, ident)
  { () }
(* FIXME: EQDEF or RDARROW instead of COLON?
          Admit inside LPAR-RPAR? *)

(* Quantified variables *)

quant_vars:
| binder_flags pat_var ty_cast COMMA quant_vars
  { () }
| proto_var proto_var+ ty_cast COMMA quant_vars
  { () }
| binder_flags pat_var ty_cast quant_suffix*
  { () }
| proto_var proto_var+ ty_cast quant_suffix*
  { () }

quant_suffix:
| LSQB separated_list(BAR, comma_list(expr_cast)) RSQB
  { () }
| LCBR expr_where RCBR (* domain *)
  { () }

(* Conditions for "if", "while", "when" *)

condition:
| expr_prefix condition
  { () }
| expr_tuple SEMI condition
  { () }
| condition_single AND condition
  { () }
| condition_single where_defn
  { () }
| DOTDOT where_defn
  { () }

condition_single:
| expr_tuple
  { () }
| preattrs(ANY) outcome_eqdef expr_seq
  { () }
| preattrs(ANY) quant_vars DOT expr_line
  { () }

(* Loop invariants and variants *)

loop_spec:
| INVARIANT condition
  { () }
| VARIANT variant
  { () }

variant:
| comma_list(variant_single)
  { () }
| LCBR comma_list(variant_single) RCBR
  { () }

variant_single:
| expr_cast
  { () }
| expr_cast WITH qualid(lident)
  { () }
| expr_cast WITH qualid(lident_op)
  { () }

(* Prototypes *)

prototype:
| attrs(lident_rich_nq) proto_signature
  { () }

proto_signature:
| proto_param* proto_cast? proto_spec*
  { () }

proto_param:
| pat_arg
  { () }
| qualifier LPAR proto_var proto_var+ COLON ty pat_spec* RPAR
  { () }
| qualifier LPAR let_defn_single RPAR (* initial argument *)
  { () }
| qualifier LPAR LET let_defn_list RPAR (* let-bindings *)
  { () }
| qualifier LPAR FUN prototype RPAR (* HO parameter *)
  { () }
| qualifier LPAR FUN fun_defn_single RPAR (* initial HO argument *)
  { () }

proto_cast:
| COLON ty_tuple
  { () }
| COLON qualifier LPAR comma_list(proto_var_cast) pat_as RPAR
  { () }

proto_var_cast:
| proto_var COLON ty
  { () }

proto_var:
| binder_flags pat_var
  { () }

proto_spec:
| REQUIRES condition
  { () }
| ENSURES condition
  { () }
| RETURNS expr_where
  { () }
| REPLIES LSQB BAR? proto_outcome RSQB
  { () }
| REPLIES COLON? BAR? proto_outcome
  { () }
| VARIANT variant
  { () }

proto_outcome:
| outcome RDARROW condition BAR proto_outcome
  { () }
| outcome RDARROW condition
  { () }
| outcome
  { () }

(* Outcomes and patterns *)

outcome:
| separated_nonempty_list(BAR, outcome_line)
  { () }

outcome_eqdef:
| outcome_line BAR outcome_eqdef
  { () }
| outcome_line EQDEF
  { () }
| named_out proto_param* EQUAL
  { () }
| pat_tuple EQUAL
  { () }

%inline outcome_line:
| named_out proto_param* pat_spec*
  { () }
| pat_line
  { () }

named_out:
| OUT attrs(ident_nq)
  { () }

pat_line:
| pat_tuple pat_spec*
  { () }

pat_spec:
| WHEN condition
  { () }
| WITH let_defn_list
  { () }
(* TODO: writes *)

pat_tuple:
| comma_list(pattern) pat_as
  { () }

pat_as:
| AS proto_var ty_cast
  { () }
| (* epsilon *)
  { () }

%inline pattern:
| binder_flags pat_app ty_cast
  { () }

%inline pat_app:
| qualid(uident) pat_arg+
  { () }
| pat_head
  { () }

pat_arg:
| binder_flags pat_head
  { () }

%inline pat_head:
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
| LPAR RPAR
  { () }
| LPAR separated_nonempty_list(BAR, pat_line) RPAR
  { () }
| LCBR pair_list(qualid(lident), COLON, pat_tuple) RCBR
  { () }
| LCBR ty_tuple RCBR
  { () }

(* Type annotations *)

%inline expr_ty_cast:
| COLON binder_flags ty
  { () }
| (* epsilon *)
  { () }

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
| attr preattrs(E)
  { () }
| E
  { () }

attrs(X):   X attr* { add_attr $1 $2 }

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
