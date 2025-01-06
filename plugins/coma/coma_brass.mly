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

(*
let colon_tail_error = format_of_string
  "This ':'-expression must be put between parentheses."
*)

let () = Exn_printer.register (fun fmt exn -> match exn with
  | Error -> Format.pp_print_string fmt "syntax error"
  | _ -> raise exn)

%}

%token <string> LIDENT CORE_LIDENT UIDENT CORE_UIDENT
%token <string> OP0 OP1 OP2 OP3 OP4
%token <Why3.Number.int_constant> INTEGER
%token <Why3.Number.real_constant> REAL
%token <string> STRING
%token <string> ATTRIBUTE
%token <Why3.Loc.position> POSITION
%token <string> RIGHTPAR_QUOTE (* )'spec *)
%token <string> RIGHTPAR_USCORE (* )_spec *)

%token  AND DO ELSE END
        FALSE FUN IF IN LET
        MODULE NOT OUT
        REC THEN TRUE WHILE (*WITH*)

%token  (*AMP*) AMPAMP (*AT*)
        BAR BARBAR
        COLON COMMA
        DOT
        EQUAL
        (*LEFTARROW*) LEFTPAR
        MINUS
        (*QSIGN*)
        RIGHTARROW RIGHTPAR
        SEMICOLON
        UNDERSCORE

%token EOF

%nonassoc (*below_BAR*) below_SEMI below_ELSE
%nonassoc (*BAR*) DOT ELSE SEMICOLON
(*%nonassoc COLON*)
%nonassoc below_COMMA
%nonassoc COMMA
%right BARBAR
%right AMPAMP
%nonassoc NOT
%right EQUAL (* LTGT LT GT *) OP4
%left OP3 MINUS
%left OP2
%left OP1
%nonassoc above_infix
%nonassoc INTEGER REAL (* stronger than MINUS *)
(* %nonassoc LEFTSQ *)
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
| FUN separated_nonempty_list(AND, fun_defn_single)
  { () }
| REC separated_nonempty_list(AND, fun_defn_single)
  { () }

fun_defn_single:
| fun_prototype EQUAL expr_match
  { () }

fun_decl:
| FUN fun_prototype
  { () }

fun_prototype:
| attrs(lident_rich) proto_clause* COLON BAR? outcome
  { () }
| attrs(lident_rich) proto_clause*
  { () }

outcome:
| separated_nonempty_list(BAR, outcome_single)
  { () }

outcome_single:
| UNDERSCORE /* pattern + spec */
  { () }
| OUT attrs(ident_nq) proto_clause*
  { () }

proto_clause:
| UNDERSCORE
  { () }

let_defn:
| LET separated_nonempty_list(AND, let_defn_single)
  { () }

let_defn_single:
| outcome EQUAL expr_match
  { () }

expr_match:
| expr_match COLON BAR? outcome
  { () }
| expr_match COLON BAR? separated_nonempty_list(BAR, match_single)
  { () }
| expr_seq
  { () }

match_single:
| outcome RIGHTARROW expr_seq
  { () }

expr_seq:
| fun_defn IN expr_seq
  { () }
| let_defn IN expr_seq
  { () }
| expr_tuple SEMICOLON expr_seq
  { () }
| expr_tuple %prec below_SEMI
  { () }

expr_tuple:
| expr_single COMMA expr_tuple
  { () }
| expr_single COMMA
  { () }
| expr_single %prec below_COMMA
  { () }

expr_single:
| RIGHTARROW expr_seq
  { () }
| IF expr_cond THEN expr_tuple ELSE expr_tuple
  { () }
| IF expr_cond THEN expr_tuple %prec below_ELSE
  { () }
| WHILE expr_cond DO expr_tuple
  { () }
| OUT qualid expr_arg*
  { () }
| expr_head
  { () }
| expr_head expr_arg+
  { () }
| expr_single AMPAMP expr_single
  { () }
| expr_single BARBAR expr_single
  { () }
| NOT expr_single
  { () }
| expr_single infix_op_4 expr_single
  { () }
| expr_single infix_op_123 expr_single
  { () }
| prefix_op expr_single %prec above_infix
  { () }
| attr expr_single %prec above_infix
  { () }
| minus_numeral
  { () }

expr_cond:
| expr_match
  { () }
| let_defn
  { () }

expr_arg:
| expr_head
  { () }
| LEFTPAR fun_defn RIGHTPAR
  { () }
| LEFTPAR let_defn RIGHTPAR
  { () }

expr_head:
| qualid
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
| expr_block
  { () }
| uqualid DOT expr_block
  { () }
| expr_dot DOT lqualid_rich
  { () }

expr_block:
| LEFTPAR expr_match RIGHTPAR
  { () }
| LEFTPAR RIGHTPAR
  { () }

(* Literals *)

minus_numeral:
| MINUS INTEGER           { Constant.(ConstInt (Number.neg_int $2)) }
| MINUS REAL              { Constant.(ConstReal (Number.neg_real $2))}

literal:
| INTEGER                 { Constant.ConstInt  $1 }
| REAL                    { Constant.ConstReal $1 }
| STRING                  { Constant.ConstStr  $1 }

(* Qualified idents *)

qualid:
| ident                   { Qident $1 }
| uqualid DOT ident       { Qdot ($1, $3) }

uqualid:
| uident                  { Qident $1 }
| uqualid DOT uident      { Qdot ($1, $3) }

lqualid:
| lident                  { Qident $1 }
| uqualid DOT lident      { Qdot ($1, $3) }

lqualid_rich:
| lident                  { Qident $1 }
| lident_op               { Qident $1 }
| uqualid DOT lident      { Qdot ($1, $3) }
| uqualid DOT lident_op   { Qdot ($1, $3) }

(*
tqualid:
| uident                  { Qident $1 }
| squalid DOT uident      { Qdot ($1, $3) }

squalid:
| sident                  { Qident $1 }
| squalid DOT sident      { Qdot ($1, $3) }
*)

(* Idents *)

(*
ident_attrs:  attrs(ident_nq)   { $1 }
lident_attrs: attrs(lident_nq)  { $1 }
uident_attrs: attrs(uident_nq)  { $1 }
*)

ident:
| uident          { $1 }
| lident          { $1 }
| lident_op       { $1 }

ident_nq:
| uident_nq       { $1 }
| lident_nq       { $1 }
| lident_op_nq    { $1 }

lident_rich:
| lident_nq       { $1 }
| lident_op_nq    { $1 }

uident:
| UIDENT          { mk_id $1 $startpos $endpos }
| CORE_UIDENT     { mk_id $1 $startpos $endpos }

uident_nq:
| UIDENT          { mk_id $1 $startpos $endpos }
| CORE_UIDENT     { let loc = floc $startpos $endpos in
                    Loc.errorm ~loc core_ident_error $1 }

lident:
| LIDENT          { mk_id $1 $startpos $endpos }
| CORE_LIDENT     { mk_id $1 $startpos $endpos }

lident_nq:
| LIDENT          { mk_id $1 $startpos $endpos }
| CORE_LIDENT     { let loc = floc $startpos $endpos in
                    Loc.errorm ~loc core_ident_error $1 }

(* Symbolic operation names *)

lident_op:
| LEFTPAR lident_op_str RIGHTPAR          { mk_id $2 $startpos $endpos }
| LEFTPAR lident_op_str RIGHTPAR_USCORE   { mk_id ($2^$3) $startpos $endpos }
| LEFTPAR lident_op_str RIGHTPAR_QUOTE    { mk_id ($2^$3) $startpos $endpos }

lident_op_nq:
| LEFTPAR lident_op_str RIGHTPAR          { mk_id $2 $startpos $endpos }
| LEFTPAR lident_op_str RIGHTPAR_USCORE   { mk_id ($2^$3) $startpos $endpos }
| LEFTPAR lident_op_str RIGHTPAR_QUOTE    { let loc = floc $startpos $endpos in
                Loc.errorm ~loc core_ident_error ("(" ^ $2 ^ ")" ^ $3) }

lident_op_str:
| op_symbol                         { Ident.op_infix $1 }
| op_symbol UNDERSCORE              { Ident.op_prefix $1 }
| MINUS     UNDERSCORE              { Ident.op_prefix "-" }
| EQUAL                             { Ident.op_infix "=" }
| MINUS                             { Ident.op_infix "-" }
| OP0 UNDERSCORE?                   { Ident.op_prefix $1 }
(*
| LEFTSQ rightsq                    { Ident.op_get $2 }
| LEFTSQ rightsq LARROW             { Ident.op_set $2 }
| LEFTSQ LARROW rightsq             { Ident.op_update $3 }
| LEFTSQ DOTDOT rightsq             { Ident.op_cut $3 }
| LEFTSQ UNDERSCORE DOTDOT rightsq  { Ident.op_rcut $4 }
| LEFTSQ DOTDOT UNDERSCORE rightsq  { Ident.op_lcut $4 }

rightsq:
| RIGHTSQ         { "" }
| RIGHTSQ_QUOTE   { $1 }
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
