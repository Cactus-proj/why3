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

type label = string * Loc.position * Ptree.attr list

type 'instr asm =
  | Alabel  of label
  | Ainstr  of 'instr
  | Ajump   of label
  | Abranch of label
  | Ahalt   of Loc.position

type exit =
  | Ehalt   of Loc.position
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

  let pp_sep fmt () = fprintf fmt "@\n"

  let asm pp_instr fmt = function
    | Alabel (l,_,_)  -> fprintf fmt "Alabel  %s" l
    | Ajump  (l,_,_)  -> fprintf fmt "Ajump   %s" l
    | Abranch (l,_,_) -> fprintf fmt "Abranch %s" l
    | Ainstr  i     -> fprintf fmt "Ainstr  %a" pp_instr i
    | Ahalt   _     -> fprintf fmt "Ahalt"

  let asm_list pp_instr fmt =
    fprintf fmt "%a" (pp_print_list ~pp_sep (asm pp_instr))

  let cfg pp_instr fmt cfg =
    let pp_id fmt id = fprintf fmt "%s" id.id_string in
    let pp_exit fmt = function
      | Ehalt _  -> fprintf fmt "halt"
      | Ejump id -> fprintf fmt "jump %a" pp_id id
      | Ebranch (id1, id2) -> fprintf fmt "branch %a,%a" pp_id id1 pp_id id2 in
    let pp_code fmt bb =
      fprintf fmt "%a@\n<%a>"
        (pp_print_list ~pp_sep pp_instr) bb.bb_code
        pp_exit bb.bb_exit in
    let pp_block _ bb =
      fprintf fmt "%a:@[%a@]@." pp_id bb.bb_name pp_code bb in
    Mid.iter pp_block cfg.cfg_code;
    fprintf fmt "entry: %s\n" cfg.cfg_entry.id_string
end
