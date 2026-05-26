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

open Why3
open Session_itp
open Controller_itp
open Format
open Decl
open Term
open Wstdlib
open Ident

let save_interval = ref 60.0

let usage_msg =
  "<session directory>\nPerform an evaluation of the axioms and lemmas"

let session_dir = Queue.create ()

let opts =
  let open Getopt in
  [
    ( Key ('d', "delay"),
      Hnd1 (AFloat, fun i -> save_interval := i),
      "<sec> set the interval between session saves (default: 60)" );
  ]

let config, env =
  Whyconf.Args.initialize opts (fun f -> Queue.add f session_dir) usage_msg

module C = Make (Unix_scheduler.Unix_scheduler)

let () =
  let d =
    if Queue.length session_dir = 1 then
      session_dir
    else (
      eprintf "You must specify exactly one session directory@.";
      Whyconf.Args.exit_with_usage usage_msg
    )
  in
  let dir =
    try Server_utils.get_session_dir ~allow_mkdir:false d with
    | Invalid_argument s ->
      eprintf "Error: %s@." s;
      Whyconf.Args.exit_with_usage usage_msg
  in
  let session = load_session dir in
  let controller = create_controller config env session in
  let found_obs, found_detached =
    try reload_files ~ignore_shapes:true controller with
    | Errors_list l ->
      List.iter (fun e -> eprintf "%a@." Exn_printer.exn_printer e) l;
      exit 1
  in
  if found_obs then eprintf "[Warning] session is obsolete@.";
  if found_detached then
    eprintf "[Warning] found detached goals or theories or transformations@.";
  set_session_max_tasks (Whyconf.running_provers_max (Whyconf.get_main config));
  let time = ref (Unix.gettimeofday ()) in
  (* let save_data () = *)
  (*   let html_filename = "hello.html" in *)
  (*   let html_file = open_out html_filename in *)
  (*   eprintf "\nSaving data in %s...%!" html_filename; *)
  (*   let prelude = *)
  (* "<html><head>\n\n\n\n\n\ *) (* \ <link rel=\"stylesheet\"
     href=\"style.css\"></head>" *)
  (*   in *)
  (*   let l = Hint.fold (fun _ x l -> x :: l) hlocs [] in *)
  (*   let l = *)
  (*     List.sort *)
  (*       (fun (loc1, _, _, _, _, _) (loc2, _, _, _, _, _) -> *)
  (*         let loc1 = Format.asprintf "%a" Loc.pp_position loc1 in *)
  (*         let loc2 = Format.asprintf "%a" Loc.pp_position loc2 in *)
  (*         String.compare loc1 loc2) *)
  (*       l *)
  (*   in *)
  (*   let body = *)
  (*     List.fold_left *)
  (*       (fun s (loc, s', nb_proved, nb_not_proved, nb_ko, steps_avg) -> *)
  (*         let loc = Format.asprintf "%a" Loc.pp_position loc in *)
  (*         Format.sprintf *)
  (* "%s<tr><td>%s</td><td>%s</td><td>%d/%d</td><td>%d</td><td>%d</td></tr>" *)
  (*           s s' loc nb_proved *)
  (*           (nb_proved + nb_not_proved) *)
  (*           nb_ko steps_avg) *)
  (*       "" l *)
  (*   in *)
  (*   let body = Format.sprintf "<body><table>%s</table></body>" body in *)
  (*   let s = Format.sprintf "<html>%s\n%s</html>" prelude body in *)
  (*   Printf.fprintf html_file "%s" s; *)
  (*   close_out html_file; *)
  (*   eprintf " done.\n%!" *)
  (* in *)
  let update_monitor w s r =
    let t = Unix.gettimeofday () in
    if t > !time +. !save_interval then time := t (* save_data () *);
    eprintf "Progress: %d/%d/%d                       \r%!" w s r
  in
  C.register_observer update_monitor;

  let proof_is_complete pa =
    match pa.Session_itp.proof_state with
    | None -> false
    | Some pr ->
      (not pa.Session_itp.proof_obsolete) && Call_provers.(pr.pr_answer = Valid)
  in
  let results = ref [] in
  let nb = ref 0 in
  let callback_tr _ _ _ = () in
  let callback_pa _ _ = () in
  let notification _ = () in
  let removed _ = () in
  let l = ref [] in
  let bisect_pa controller (i, paid, pa) =
    let pid = pa.parent in
    let task = get_task controller.controller_session pid in
    let goal = Task.task_goal_fmla task in
    let pr = Task.task_goal task in
    let () =
      match pr.pr_name.id_loc with
      | None ->
        Format.printf "Trying to bisect on goal %a with no loc@."
          Pretty.print_term goal
      | Some loc ->
        Format.printf "Trying to bisect on goal %a with loc %a@."
          Pretty.print_term goal Loc.pp_position loc
    in
    let hlocs = Hint.create 1024 in
    let trans_list = ref [] in
    let save_ident (loc, opt) =
      let i = Loc.hash loc in
      try
        let loc, s', nb_proved, nb_not_proved, nb_ko, steps_avg =
          Hint.find hlocs i
        in
        let nb_ko, steps_avg =
          match opt with
          | None -> (nb_ko + 1, steps_avg)
          | Some steps -> (nb_ko, steps_avg + steps)
        in
        Hint.replace hlocs i
          (loc, s', nb_proved, nb_not_proved, nb_ko, steps_avg)
      with
      | _ -> assert false
      (* let nb_ko, steps_avg = *)
      (*   match opt with *)
      (*   | None -> (1, 0) *)
      (*   | Some steps -> (0, steps) *)
      (* in *)
      (* assert false *)
      (* Hint.add hlocs i (loc, "", 0, 0, nb_ko, steps_avg) *)
    in

    let save_decl (d, b) =
      let modify_loc_info (*s*) loc =
        let i' = Loc.hash loc in
        let is_def =
          match d.d_node with
          | Dlogic _ -> true
          | _ -> false
        in
        if (not is_def) && not b then
          let trans_name = Format.sprintf "evalaxiom_%d_%d" i i' in
          let trans =
            Trans.add_decls [ d ]
            (* match d.d_node with *)
            (* | Dlogic dl -> *)
            (*   Trans.fold_decl *)
            (*     (fun d' task -> *)
            (*       match d'.d_node with *)
            (*       (* Replace empty definition *) *)
            (* | Dlogic dl' when Weakhtbl.tag_equal d'.d_tag d.d_tag -> *)
            (*         Task.add_decl task d *)
            (*       | _ -> Task.add_decl task d') *)
            (*     None *)
            (* | _ -> Trans.add_decls [ d ] *)
          in
          try
            Trans.register_transform ~desc:"" trans_name trans;
            trans_list := (loc, trans_name) :: !trans_list
          with
          | _ -> ()
      in
      (*   try *)
      (*     let loc, s', nb_proved, nb_not_proved, nb_ko, steps_avg = *)
      (*       Hint.find hlocs i' *)
      (*     in *)
      (*     let nb_proved, nb_not_proved = *)
      (*       if b = true then *)
      (*         (nb_proved + 1, nb_not_proved) *)
      (*       else *)
      (*         (nb_proved, nb_not_proved + 1) *)
      (*     in *)
      (*     Hint.replace hlocs i' *)
      (*       (loc, s', nb_proved, nb_not_proved, nb_ko, steps_avg) *)
      (*   with *)
      (*   | _ -> *)
      (*     let nb_proved, nb_not_proved = *)
      (*       if b = true then *)
      (*         (1, 0) *)
      (*       else *)
      (*         (0, 1) *)
      (*     in *)
      (*     Hint.add hlocs i' (loc, s, nb_proved, nb_not_proved, 0, 0) *)
      (* in *)
      (* let s = Format.asprintf "%a" Pretty.print_decl d in *)
      match d.d_node with
      | Dlogic dl ->
        List.iter
          (fun (ls, _) ->
            match ls.ls_name.id_loc with
            | None -> ()
            | Some loc -> modify_loc_info (*s*) loc)
          dl
      | Dind (_, dl) ->
        List.iter
          (fun (ls, _) ->
            match ls.ls_name.id_loc with
            | None -> ()
            | Some loc -> modify_loc_info (*s*) loc)
          dl
      | Dprop (_, _, t) -> (
        match t.t_loc with
        | None -> ()
        | Some loc -> modify_loc_info (*s*) loc)
      | _ -> assert false
    in
    let bsdone b rem_str a =
      if not b then (
        Format.printf "No task reduction@.";
        incr nb
      ) else (
        Format.printf "BSDONE for goal %a@." Pretty.print_term goal;
        Format.printf "Proof attempts : %d@."
          (List.length
             (get_proof_attempts controller.controller_session
                (get_proof_attempt_parent controller.controller_session paid)));
        Array.iter save_decl a;
        let evaldone l' =
          Format.printf "EVALDONE for goal %a@." Pretty.print_term goal;
          List.iter
            (fun (_, trans) -> Trans.unregister_transform trans)
            !trans_list;
          (* List.iter save_ident l'; *)
          incr nb
        in
        C.evaluate_hyps ~callback_tr ~callback_pa ~notification ~removed
          ~rem_str ~trans:!trans_list ~evaldone controller paid
      )
    in
    Format.printf "Lets go@.";
    C.bisect_proof_attempt ~callback_tr ~callback_pa ~notification ~removed
      ~bsdone controller paid
  in
  (* let trans_list = ref [] in *)
  (* let hlocs = Hint.create 1024 in *)
  (* let save_ident (loc, opt) = *)
  (*   let i = Loc.hash loc in *)
  (*   try *)
  (*     let loc, s', nb_proved, nb_not_proved, nb_ko, steps_avg = *)
  (*       Hint.find hlocs i *)
  (*     in *)
  (*     let nb_ko, steps_avg = *)
  (*       match opt with *)
  (*       | None -> (nb_ko + 1, steps_avg) *)
  (*       | Some steps -> (nb_ko, steps_avg + steps) *)
  (*     in *)
  (* Hint.replace hlocs i (loc, s', nb_proved, nb_not_proved, nb_ko,
     steps_avg) *)
  (*   with *)
  (*   | _ -> () *)
  (*   (*assert false*) *)
  (*   (* let nb_ko, steps_avg = *) *)
  (*   (*   match opt with *) *)
  (*   (*   | None -> (1, 0) *) *)
  (*   (*   | Some steps -> (0, steps) *) *)
  (*   (* in *) *)
  (*   (* assert false *) *)
  (*   (* Hint.add hlocs i (loc, "", 0, 0, nb_ko, steps_avg) *) *)
  (* in *)
  (* let save_decl (d, b) = *)
  (*   let modify_loc_info (*s*) loc = *)
  (*     let i' = Loc.hash loc in *)
  (*     let is_def = *)
  (*       match d.d_node with *)
  (*       | Dlogic _ -> true *)
  (*       | _ -> false *)
  (*     in *)
  (*     if (not is_def) && not b then *)
  (*       let trans_name = Format.sprintf "evalaxiom_%d" i' in *)
  (*       let trans = *)
  (*         Trans.add_decls [ d ] *)
  (*         (* match d.d_node with *) *)
  (*         (* | Dlogic dl -> *) *)
  (*         (*   Trans.fold_decl *) *)
  (*         (*     (fun d' task -> *) *)
  (*         (*       match d'.d_node with *) *)
  (*         (*       (* Replace empty definition *) *) *)
  (*         (* | Dlogic dl' when Weakhtbl.tag_equal d'.d_tag d.d_tag -> *) *)
  (*         (*         Task.add_decl task d *) *)
  (*         (*       | _ -> Task.add_decl task d') *) *)
  (*         (*     None *) *)
  (*         (* | _ -> Trans.add_decls [ d ] *) *)
  (*       in *)
  (*       try *)
  (*         Trans.register_transform ~desc:"" trans_name trans; *)
  (*         trans_list := (loc, trans_name) :: !trans_list *)
  (*       with *)
  (*       | _ -> () *)
  (*   in *)
  (*   (*   try *) *)
  (*   (*     let loc, s', nb_proved, nb_not_proved, nb_ko, steps_avg = *) *)
  (*   (*       Hint.find hlocs i' *) *)
  (*   (*     in *) *)
  (*   (*     let nb_proved, nb_not_proved = *) *)
  (*   (*       if b = true then *) *)
  (*   (*         (nb_proved + 1, nb_not_proved) *) *)
  (*   (*       else *) *)
  (*   (*         (nb_proved, nb_not_proved + 1) *) *)
  (*   (*     in *) *)
  (*   (*     Hint.replace hlocs i' *) *)
  (*   (*       (loc, s', nb_proved, nb_not_proved, nb_ko, steps_avg) *) *)
  (*   (*   with *) *)
  (*   (*   | _ -> *) *)
  (*   (*     let nb_proved, nb_not_proved = *) *)
  (*   (*       if b = true then *) *)
  (*   (*         (1, 0) *) *)
  (*   (*       else *) *)
  (*   (*         (0, 1) *) *)
  (*   (*     in *) *)
  (*   (*     Hint.add hlocs i' (loc, s, nb_proved, nb_not_proved, 0, 0) *) *)
  (*   (* in *) *)
  (*   (* let s = Format.asprintf "%a" Pretty.print_decl d in *) *)
  (*   match d.d_node with *)
  (*   | Dlogic dl -> *)
  (*     List.iter *)
  (*       (fun (ls, _) -> *)
  (*         match ls.ls_name.id_loc with *)
  (*         | None -> () *)
  (*         | Some loc -> modify_loc_info (*s*) loc) *)
  (*       dl *)
  (*   | Dind (_, dl) -> *)
  (*     List.iter *)
  (*       (fun (ls, _) -> *)
  (*         match ls.ls_name.id_loc with *)
  (*         | None -> () *)
  (*         | Some loc -> modify_loc_info (*s*) loc) *)
  (*       dl *)
  (*   | Dprop (_, _, t) -> ( *)
  (*     match t.t_loc with *)
  (*     | None -> () *)
  (*     | Some loc -> modify_loc_info (*s*) loc) *)
  (*   | _ -> assert false *)
  (* in *)
  (* let rec bisect_pa l = *)
  (*   match l with *)
  (*   | [] -> *)
  (*     (* save_data (); *) *)
  (*     exit 0 *)
  (*   | (paid, pa) :: tl -> *)
  (*     let pid = pa.parent in *)
  (*     let task = get_task controller.controller_session pid in *)
  (*     let goal = Task.task_goal_fmla task in *)
  (*     let pr = Task.task_goal task in *)
  (*     let () = *)
  (*       match pr.pr_name.id_loc with *)
  (*       | None -> *)
  (*         Format.printf "Trying to bisect on goal %a with no loc@." *)
  (*           Pretty.print_term goal *)
  (*       | Some loc -> *)
  (*         Format.printf "Trying to bisect on goal %a with loc %a@." *)
  (*           Pretty.print_term goal Loc.pp_position loc *)
  (*     in *)
  (*     let bsdone b rem_str a = *)
  (*       if not b then ( *)
  (*         Format.printf "No task reduction@."; *)
  (*         bisect_pa tl *)
  (*       ) else ( *)
  (*         Format.printf "BSDONE for goal %a@." Pretty.print_term goal; *)
  (*         trans_list := []; *)
  (*         Array.iter save_decl a; *)
  (*         let evaldone l = *)
  (*           Format.printf "EVALDONE for goal %a@." Pretty.print_term goal; *)
  (*           (* Unix.sleep 3; *) *)
  (*           List.iter *)
  (*             (fun (_, trans) -> Trans.unregister_transform trans) *)
  (*             !trans_list; *)
  (*           trans_list := []; *)
  (*           List.iter save_ident l; *)
  (*           bisect_pa tl *)
  (*         in *)
  (*         C.evaluate_hyps ~callback_tr ~callback_pa ~notification ~removed *)
  (*           ~rem_str ~trans:!trans_list ~evaldone controller paid *)
  (*       ) *)
  (*     in *)
  (*     C.bisect_proof_attempt ~callback_tr ~callback_pa ~notification ~removed *)
  (*       ~bsdone controller paid *)
  (* in *)
  let i = ref 0 in
  Session_itp.session_iter_proof_attempt
    (fun paid pa ->
      if proof_is_complete pa then (
        l := (!i, paid, pa) :: !l;
        i := !i + 1
      ))
    controller.controller_session;
  let hella _ =
    let _, _, id = List.hd !l in
    Format.printf "In hella@.";
    C.schedule_transformation controller id.parent "remove" [ "______" ]
      ~callback:(fun _ -> Format.printf "Jusqu'au boud@.")
      ~notification
    (* C.h controller id *)
    (* incr nb *)
  in
  let hello _ =
    let _, _, id = List.hd !l in
    Format.printf "In hello@.";
    C.schedule_transformation controller id.parent "remove" [ "______" ]
      ~callback:hella ~notification
    (* C.h controller id *)
    (* incr nb *)
  in
  let e () =
    let _, _, id = List.hd !l in
    Format.printf "In e@.";
    C.schedule_transformation controller id.parent "remove" [ "______" ]
      ~callback:hello ~notification
    (* C.h controller id *)
    (* incr nb *)
  in
  Format.printf "The List of pa has len %d@." (List.length !l);
  (* bisect_pa !l; *)
  let len = List.length !l in
  let hello _ =
    let prev_nb = ref (-1) in
    bisect_pa controller (List.nth !l !nb);
    (* while !nb < len - 1 do *)
    (*   Format.printf "WHILe@." *)
    (* if !prev_nb = !nb then *)
    (*   Format.printf "Sleep@." (* Unix.sleep 10 *) *)
    (* else ( *)
    (*   incr prev_nb; *)
    (*   e () *)
    (* ) *)
    (* done; *)
    Format.printf "Bye@."
    (* exit 0 *)
  in
  let _, _, id = List.hd !l in
  C.schedule_transformation controller id.parent "remove" [ "______" ]
    ~callback:hello ~notification;
  (* bisect_pa !l; *)
  Unix_scheduler.Unix_scheduler.main_loop ~prompt:"" (fun _ -> ())
