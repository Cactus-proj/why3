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
    | Alabel (lab, loc, attrs) ->
        (* FIXME: fail if lab already exists *)
        let attrs = List.fold_left (fun acc -> function
          | Ptree.ATstr a ->
              Sattr.add a acc
          | _ -> acc) Sattr.empty attrs in
        Hashtbl.add labels lab (id_register (id_user ~attrs lab loc))
    | _ -> () in
  List.iter register_label il;
  if not (Hashtbl.mem labels entry) then
    Loc.errorm "no such label %s" entry;
  let find_label (lab, loc, _attrs) =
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
        if id'.id_attrs <> Sattr.empty then
          Sattr.iter
            (fun a -> Format.printf "%s/%s: %s@." id.id_string id'.id_string a.attr_string)
            id'.id_attrs;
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
  let invariant id = String.starts_with ~prefix:"invariant'" id.id_string in
  let rec dfs code id =
    if Hid.mem visited id then code else (
      Hid.add visited id ();
      let bb = Mid.find id code in
      match bb.bb_exit with
      | Ehalt _ -> code
      | Ejump id1 when Hid.find pred id1 = 1 && not (invariant id1) ->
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


let g_iter_succ f cfg source =
  match (Mid.find source cfg.cfg_code).bb_exit with
  | Ehalt _   -> ()
  | Ejump id1 -> f id1
  | Ebranch (id1, id2) -> f id1; f id2

let g_pred cfg =
  let visited = Hid.create 16 in
  let preds = Hid.create 16 in
  let add_pred id p =
    Hid.replace preds id (try p :: Hid.find preds id
                          with Not_found -> [p]) in
  let rec dfs id =
    if not (Hid.mem visited id) then (
      Hid.add visited id ();
      match (Mid.find id cfg.cfg_code).bb_exit with
      | Ehalt _   -> ()
      | Ejump id1 -> add_pred id1 id; dfs id1
      | Ebranch (id1, id2) ->
          add_pred id1 id; dfs id1; add_pred id2 id; dfs id2
    ) in
  dfs cfg.cfg_entry;
  fun s -> Hid.find preds s

(* This function is taken from the sources of OCamlGraph.
   It implements Lengauer-Tarjan algorithm. *)
let dominator cfg =
  let size     = Mid.cardinal cfg.cfg_code in
  let bucket   = Hid.create size (* node n -> *)
  and dfnum_h  = Hid.create size (* node -> DFS number *)
  and parent   = Hid.create size (* node -> parent in DFS tree*)
  and semi_h   = Hid.create size (* node -> semidominator *)
  and ancestor = Hid.create size (* node -> *)
  and best     = Hid.create size (* node -> *)
  and samedom  = Hid.create size (* node -> node with same idom *)
  and idom     = Hid.create size (* node n -> idom n *)
  and vertex   = Array.make size cfg.cfg_entry (* DFS number -> node *)
  and nn = ref 0 in
  let dfnum x = try Hid.find dfnum_h x with Not_found -> assert false
  and semi = Hid.find semi_h in
  let dfs n0 =
    let stack = Stack.create () in
    let loop () =
      while not (Stack.is_empty stack) do
        let n,p = Stack.pop stack in
        if not (Hid.mem dfnum_h n) then begin
          let enn = !nn in
          Hid.add dfnum_h n enn;
          vertex.(enn) <- n;
          begin match p with
            | Some p -> Hid.add parent n p
            | None -> () end;
          nn := enn + 1;
          g_iter_succ
            (fun m ->
               if not (Hid.mem dfnum_h m) then Stack.push (m, Some n) stack)
            cfg n
        end
      done
    in
    Stack.push (n0,None) stack;
    loop ()
  in
  let rec ancestor_with_lowest_semi v =
    try
      let a = Hid.find ancestor v in
      let b = ancestor_with_lowest_semi a in
      let () = Hid.replace ancestor v (Hid.find ancestor a) in
      let best_v = Hid.find best v in
      if dfnum(semi b) < dfnum(semi best_v)
      then (Hid.replace best v b; b)
      else best_v
    with Not_found -> Hid.find best v
  in
  let link p n =
    Hid.replace ancestor n p;
    Hid.replace best n n;
  in
  let gp = g_pred cfg in
  let semidominator n =
    let s = Hid.find parent n in
    List.fold_left
      (fun s v ->
         let s' =
           if dfnum v <= dfnum n
           then v
           else semi(ancestor_with_lowest_semi v)
         in
         if dfnum s' < dfnum s then s' else s
      )
      s
      (gp n)
  in
  let () = dfs cfg.cfg_entry in
  let lastn = !nn - 1 in
  while decr nn; !nn > 0 do (* skip over the root node *)
    let i = !nn in
    let n = vertex.(i) in
    let p = Hid.find parent n in
    let s = semidominator n in
    Hid.add semi_h n s;
    Hid.add bucket s  n;
    link p n;
    (* now that the path from p to v is in the forest,
       calculate the dominator of v based on the first clause of the
       Dominator Theorem, otherwise defer until y's dominator is known *)
    List.iter
      (fun v ->
         let y = ancestor_with_lowest_semi v in
         if Ident.id_equal (semi y) (semi v)
         then Hid.add idom v p
         else Hid.add samedom v y;
         Hid.remove bucket p (*could use H.remove_all if we used extlib*)
      )
      (Hid.find_all bucket p)
  done;
  (* now all the defered calculations can be done *)
  for i = 1 to lastn do
    let n = vertex.(i) in
    try
      Hid.add idom n (Hid.find idom (Hid.find samedom n))
    with Not_found -> ()
  done;
  Hid.find idom
