(********************************************************************)
(*                                                                  *)
(*  The Why3 Verification Platform   /   The Why3 Development Team  *)
(*  Copyright 2010-2023 --  Inria - CNRS - Paris-Saclay University  *)
(*                                                                  *)
(*  This software is distributed under the terms of the GNU Lesser  *)
(*  General Public License version 2.1, with the special exception  *)
(*  on linking described in file LICENSE.                           *)
(*                                                                  *)
(********************************************************************)

%{
open Why3
open While_syntax

let mk_pstmt d loc = { pstmt_desc = d; pstmt_loc = Loc.extract loc }

%}

%token HALT SKIP

%start <While_syntax.prog> prog
%start <unit> dummy

%%

prog:
| uses* while_stmt EOF
  { $1, $2 }

uses:
| USE EXPORT tqualid
  { Puseexport $3 }
| USE boption(IMPORT) n = tqualid q = option(preceded(AS, uident))
  { let loc = floc $startpos $endpos in
    if $2 && q = None then Loc.warning ~loc ~id:warn_redundant_import
      "the keyword `import' is redundant here and can be omitted";
    (Puseimport ($2, n, q) ) }

while_stmt:
| s = while_stmt_desc
  { mk_pstmt s $loc }

while_stmt_desc:
| LEFTPAR while_stmt_desc RIGHTPAR
  { $2 }
| HALT
  { PShalt }
| SKIP
  { PSskip }
| BREAK
  { PSbreak }
| CONTINUE
  { PScontinue }
| ASSERT LEFTBRC t=term RIGHTBRC
  { PScut t }
| while_stmt SEMICOLON while_stmt
  { PSseq ($1, $3) }
| IF LEFTPAR c=term RIGHTPAR THEN t=while_stmt ELSE e=while_stmt END
  { PSite (c, t, e) }
| WHILE LEFTPAR c=term RIGHTPAR INVARIANT i=term DO b=while_stmt DONE
  { PSloop (c, i, b) }
| LET id=ident ty=oftyp EQUAL t=term
  { PSlet (id, t, ty) }
| LET hd=ident COMMA tl=ident EQUAL t=term
  { PSmatch (hd, tl, t) }
| id=ident EQUAL t=term
  { PSset (id, t) }

oftyp:
| COLON t=ty { t }

/* silent Menhir's errors about unreachable non terminal symbols */

dummy:
| module_head_parsing_only scope_head_parsing_only dummy_decl* EOF
    { }

dummy_decl:
| meta_decl {}
| use_clone_parsing_only {}
| prog_decl {}
| pure_decl {}
