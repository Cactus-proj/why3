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

open Why3
open Ptree
open Ident
open Asm_syntax

module Coma = Coma_syntax

let mk_coma_expr ?(loc=Loc.dummy_position) e = Coma.{
  pexpr_desc = e;
  pexpr_loc  = loc;
}

let mk_id      = Ptree_helpers.ident
let id2term id = Ptree_helpers.term (Tident (Qident id))

let idgen str =
  let r = ref 0 in
  fun () ->
    incr r;
    mk_id (str ^ (string_of_int !r))

let idout    = idgen "out"
let idloop   = idgen "loop"
let idif     = mk_id "if"
let idhalt   = mk_id "halt"
let idfail   = mk_id "fail"
let idunlist = mk_id "unList"

let pty_bool    = PTtyapp (Qident (mk_id "bool"),[])
let pty_int     = PTtyapp (Qident (mk_id "int"), [])
let pty_list t  = PTtyapp (Qident (mk_id "list"),[t])
let pty_listint = pty_list pty_int

let cut   p e  = Coma.PEcut ([p, true], e)
let sym   h    = Coma.PEsym (h)
let lam   p e  = Coma.PElam (p, e)
let (>>)  e d  = Coma.PEdef (e, true, [d])
let (>>>) e dl = Coma.PEdef (e, false, dl)
let (--)  e t  = Coma.PEapp (e, t)

let (>>!)  e d  = mk_coma_expr (e >> d)
let (>>>!) e dl = mk_coma_expr (e >>> dl)
let (--!)  e t  = mk_coma_expr (e -- t)
let esym   h    = mk_coma_expr (sym (Ptree.Qident h))
let elam   p e  = mk_coma_expr (lam p e)
let (!)    e    = mk_coma_expr (e)

let hif     = esym idif
let hid id  = esym id
let hunlist = esym idunlist
let hhalt   = esym idhalt
let hfail   = esym idfail

let def ?(loc=Loc.dummy_position) n w pl b =
  Coma.{
    pdefn_loc = loc ;
    pdefn_desc = {
      pdefn_name = n ;
      pdefn_writes = w ;
      pdefn_params = pl ;
      pdefn_body = b } }

let annot_str str t =
  let attr = (ATstr (Ident.create_attribute str)) in
  { t with term_desc = Tattr (attr, t)}

let annot_inv    t = annot_str "expl:invariant" t
let annot_assert t = annot_str "expl:assertion" t

let haltdef = def idhalt [] [] !(Coma.PEany)
let faildef = def idfail [] [] !(cut (Ptree_helpers.term Tfalse) !(Coma.PEbox hhalt))

let ifdef =
  let idthen = mk_id "then" in
  let idelse = mk_id "else" in
  let idq    = mk_id "q" in
  let bool_q = id2term idq in
  let hthen  = esym idthen in
  let helse  = esym idelse in
  let d =
     !Coma.PEany
     >>! def idthen [] [] !(cut bool_q !(Coma.PEbox hthen))
     >>! def idelse [] [] !(cut (Ptree_helpers.term (Tnot bool_q)) !(Coma.PEbox helse))
  in
  def idif [] [Coma.PPv (idq,pty_bool); Coma.PPc (idthen,[],[]); Coma.PPc (idelse,[],[])] d

let str2term str =
  let lb = Lexing.from_string str in
  Why3.Lexer.parse_term lb


let transl (cfg: 'instr Asm_syntax.cfg) (*model: 'instr -> ...*)
  : Coma.pdefn list =
  
  let tt s = {
    id_str = s ;
    id_ats = [] ;
    id_loc = Loc.dummy_position;
  } in
  let bb2def _ { bb_name; bb_code; bb_exit } acc =
    let n = tt bb_name.id_string in
    def n [] [] (esym n) :: acc
  in
  Mid.fold bb2def cfg.cfg_code []
