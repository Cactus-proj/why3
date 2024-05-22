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

type label = string * Loc.position (* Ptree.ident ? *)

type 'instr asm =
  | Alabel  of label
  | Ainstr  of 'instr
  | Ajump   of label
  | Abranch of label
  | Ahalt

type exit =
  | Ehalt
  | Ejump   of ident
  | Ebranch of ident * ident

type 'instr basic_block = {
  bb_name: ident;
  bb_code: 'instr list;
  bb_exit: exit;
}

type 'instr cfg = {
  cfg_entry: ident;
  cfg_code : 'instr basic_block Mid.t;
}

module PP = struct
  open Format

  let cfg print_instr fmt cfg =
    let print_id fmt id = fprintf fmt "%s" id.id_string in
    let print_instr fmt i = fprintf fmt "%a@\n" print_instr i in
    let print_exit fmt = function
      | Ehalt -> fprintf fmt "halt"
      | Ejump id -> fprintf fmt "jump %a" print_id id
      | Ebranch (id1, id2) -> fprintf fmt "branch %a,%a" print_id id1 print_id id2 in
    let print_code fmt bb =
      List.iter (print_instr fmt) bb.bb_code;
      print_exit fmt bb.bb_exit in
    let print_block _ bb =
      fprintf fmt "%a:@[%a@]@\n" print_id bb.bb_name print_code bb in
    Mid.iter print_block cfg.cfg_code;
    fprintf fmt "entry: %s@\n" cfg.cfg_entry.id_string
end
