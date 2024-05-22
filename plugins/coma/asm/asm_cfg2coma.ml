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
open Ident
open Asm_syntax

let rec transl (cfg : 'instr Asm_syntax.cfg) : Coma_syntax.pdefn list =
  (* cfg_entry: ident; cfg_code : 'instr basic_block Mid.t; *)
  assert false
  (* let params = assert false in
  let e = {
      pdefn_loc = Loc.dummy_position;
      pdefn_desc = {
        pdefn_name = Ptree_helpers.ident "ASM";
        pdefn_writes = [];
        pdefn_params = List.map (fun (i,t) -> Coma_syntax.PPv (i,t)) params;
        pdefn_body = coma
      } }
  in *)
