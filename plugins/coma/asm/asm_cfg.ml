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

let transl ?(entry="main") (il: 'instr asm list) =
  (* first pass: register labels as idents *)
  let labels = Hashtbl.create 16 in (* string -> ident *)
  let register_label = function
    | Alabel (lab, loc) ->
        (* FIXME: fail if lab already exists *)
        Hashtbl.add labels lab (id_register (id_user lab loc))
    | _ -> () in
  List.iter register_label il;
  if not (Hashtbl.mem labels entry) then
    Loc.errorm "no such label %s" entry;
  let find_label (lab, loc) =
    try Hashtbl.find labels lab
    with Not_found -> Loc.errorm ~loc "unbound label %s" lab in
  (* second pass: build the basic blocks *)
  let blocks = ref Mid.empty in
  let emit_bloc id code exit =
    let bb = { bb_name = id; bb_code = List.rev code;
               bb_exit = exit } in
    blocks := Mid.add id bb !blocks in
  let rec build id code = function
    | [] ->
        Loc.errorm ""
    | Ahalt loc :: il ->
        emit_bloc id code (Ehalt loc);
        (match il with
         | [] -> ()
         | Alabel lab :: il -> build (find_label lab) [] il
         | _ -> Loc.errorm "...")
    | Ainstr i :: il ->
        build id (i :: code) il
    | Alabel lab :: il ->
        let id' = find_label lab in
        emit_bloc id code (Ejump id');
        build id' [] il
    | Ajump lab :: il ->
        let id' = find_label lab in
        emit_bloc id code (Ejump id');
        ignore (continue il)
    | Abranch lab :: il ->
        let id' = find_label lab in
        let idc = continue il in
        emit_bloc id code (Ebranch (id', idc))
  and continue = function
    | Alabel lab :: il ->
        let id = find_label lab in
        build id [] il; id
    | il ->
        let id = id_register (id_fresh "dummy") in
        build id [] il; id
  in
  ignore (continue il);
  { cfg_entry = Hashtbl.find labels entry;
    cfg_code  = !blocks }

(* remove unreachable blocks and merge sequential blocks *)
let purge_cfg cfg =
  (* a first DFS to compute reachable blocks *)
  let visited = Hid.create 16 in
  let pred = Hid.create 16 in
  let add_pred id =
    Hid.replace pred id (try 1 + Hid.find pred id
                         with Not_found -> 1) in
  let rec dfs id =
    if not (Hid.mem visited id) then (
      Hid.add visited id ();
      match (Mid.find id cfg.cfg_code).bb_exit with
      | Ehalt _   -> ()
      | Ejump id1 -> add_pred id1; dfs id1
      | Ebranch (id1, id2) ->
          add_pred id1; dfs id1; add_pred id2; dfs id2
    ) in
  dfs cfg.cfg_entry;
  let keep id _ = Hid.mem visited id in
  let code = Mid.filter keep cfg.cfg_code in
  (* a second DFS to merge sequential blocks *)
  Hid.clear visited;
  let rec dfs code id =
    if Hid.mem visited id then code else (
      Hid.add visited id ();
      let bb = Mid.find id code in
      match bb.bb_exit with
      | Ehalt _ -> code
      | Ejump id1 when Hid.find pred id1 = 1 ->
          let bb1 = Mid.find id1 code in
          let code = Mid.remove id1 code in
          let bb = { bb with
                     bb_code = bb.bb_code @ bb1.bb_code;
                     bb_exit = bb1.bb_exit } in
          let code = Mid.add id bb code in
          Hid.remove visited id;
          dfs code id
      | Ejump id1 -> dfs code id1
      | Ebranch (id1, id2) ->
          dfs (dfs code id1) id2
    ) in
  { cfg with cfg_code = dfs code cfg.cfg_entry }
