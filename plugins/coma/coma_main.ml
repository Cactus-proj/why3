(********************************************************************)
(*                                                                  *)
(*  The Why3 Verification Platform   /   The Why3 Development Team  *)
(*  Copyright 2010-2025 --  Inria - CNRS - Paris-Saclay University  *)
(*                                                                  *)
(*  This software is distributed under the terms of the GNU Lesser  *)
(*  General Public License version 2.1, with the special exception  *)
(*  on linking described in file LICENSE.                           *)
(********************************************************************)

open Why3
open Wstdlib
open Term
open Theory
open Pmodule
open Coma_logic
open Coma_syntax
open Coma_typing
open Ptree

let debug = Debug.register_flag "coma" ~desc:"Coma@ plugin@ debug@ flag."

let debug_no_eval = Debug.register_flag "coma_no_eval"
  ~desc:"Do@ not@ simplify@ pattern@ matching@ in@ Coma@ proof@ obligations."

let coma_language = Env.register_language Pmodule.mlw_language (Mstr.map (function (_,_,x) -> x))

let read_coma_module env path s =
  let path = if path = [] then ["why3"; s] else path in
  try let mm = Env.read_library coma_language env path in
      Mstr.find_exn (Pmodule.ModuleNotFound (path, s)) s mm
  with Env.InvalidFormat _ ->
      let mm = Env.read_library Pmodule.mlw_language env path in
      c_empty, Mhs.empty, Mstr.find_exn (Pmodule.ModuleNotFound (path, s)) s mm

let find_module env cenv q = match q with
  | Qident {id_str = nm} ->
      (try Mstr.find nm cenv with Not_found -> read_coma_module env [] nm)
  | Qdot (p, {id_str = nm}) ->
      read_coma_module env (Typing.string_list_of_qualid p) nm

let eval_match = let pr = Decl.create_prsymbol (Ident.id_fresh "dummy'pr") in
  fun muc vl f -> try Eval_match.eval_match ~keep_trace:false muc.muc_intf.muc_known f
    with Not_found -> (* make a throwout muc with the required imports *)
      let muc = Pmodule.add_pdecl ~vc:false muc @@ Pdecl.create_pure_decl @@
        Decl.create_prop_decl Decl.Pgoal pr @@ Term.t_forall_close vl [] f in
      Eval_match.eval_match ~keep_trace:false muc.muc_intf.muc_known f

let eval_match muc vl f =
  if Debug.test_flag debug_no_eval then f else eval_match muc vl f

let add_def (c,muc) (flat,dfl) =
  Debug.dprintf debug "\n@[%a@]@." Coma_syntax.PP.pp_def_block dfl;
  let c, gl = vc_defn (c_known c muc.muc_intf.muc_theory.uc_known) flat dfl in
  let add muc ({hs_name = {Ident.id_string = s}}, f) =
    let pr = Decl.create_prsymbol (Ident.id_fresh ("vc_" ^ s)) in
    let d = Decl.create_prop_decl Decl.Pgoal pr (eval_match muc [] f) in
    Pmodule.add_pdecl ~vc:false muc (Pdecl.create_pure_decl d) in
  let muc = List.fold_left add muc gl in
  let add muc (id, vl, f) =
    let ls = create_psymbol id (List.map (fun v -> v.vs_ty) vl) in
    let d = Decl.make_ls_defn ls vl (eval_match muc vl f) in
    let d = Decl.create_logic_decl [d] in
    Pmodule.add_pdecl ~vc:false muc (Pdecl.create_pure_decl d) in
  let add muc (h,_,_,_) = List.fold_left add muc (vc_spec c h) in
  c, List.fold_left add muc dfl

let record_defs mhs dl =
    List.fold_left
      (fun acc (_,l) ->
         List.fold_left
           (fun acc (h,wr,pl,body) ->
              assert (not (Mhs.mem h acc));
              Mhs.add h (h,wr,pl,body) acc)
           acc l)
      mhs
      dl

let add_def c defs muc flat bl =
  let muc, dfl = type_defn_list muc flat bl in
  let (c,muc) = List.fold_left add_def (c, muc) dfl in
  let defs = record_defs defs dfl in
  (c, defs,muc)

let union_defs = Mhs.union (fun _ _ _ -> assert false)

let add_top env cenv menv (c, defs, muc) = function
  | Blo b -> add_def c defs muc false b
  | Mlw d ->
      c, defs, Typing.Unsafe.add_decl muc env menv d
  | Use (Puseexport q) ->
      let n,d,m = find_module env cenv q in
      c_merge c n, union_defs defs d, Pmodule.use_export muc m
  | Use (Puseimport (import, q, a)) ->
      let n,d,m = find_module env cenv q in
      let import = import || a = None in
      let id = match a,q with
        | Some id, _
        | None, Qident id
        | None, Qdot (_, id) -> id in
      let muc = Pmodule.open_scope muc id.id_str in
      let muc = Pmodule.use_export muc m in
      c_merge c n, union_defs defs d, Pmodule.close_scope ~import muc

let read_module env path (cenv, menv) (nm, dl) =
  let id = Typing.Unsafe.create_user_id nm in
  let muc = Pmodule.create_module env ~path id in
  let add_top = add_top env cenv menv in
  let c,defs,muc =
    List.fold_left add_top (c_empty, Mhs.empty, muc) dl
  in
  let m = Pmodule.close_module muc and nm = nm.id_str in
  (* List.iter (fun (_, defs) ->
     Format.printf "Begin M(%s)@." nm;
     List.iter (fun (hsym, _, _, _) ->
     Format.printf "\t\t%s@." hsym.hs_name.id_string) defs; Format.printf "End M@.") defs;
  *)
  Mstr.add nm (c,defs,m) cenv, Mstr.add nm m menv

let _count = ref 0

let read_channel_coma env path file c =
  incr _count;
  Format.printf "read_channel_coma(%d, %s)@." !_count file;
  let ast = Coma_lexer.parse_channel file c in
  if Debug.test_flag Typing.debug_parse_only then Mstr.empty else
    let res = fst (List.fold_left (read_module env path) (Mstr.empty, Mstr.empty) ast) in
(*
    Format.printf "Begin MM@.";
      Mstr.iter (fun id (_, defns, _) -> Format.printf "\tBegin module %s@." id;
        List.iter (fun (_, defns) ->
          List.iter (fun (hsym, _, _, _) -> Format.printf "\t\t%s.%s@." id hsym.hs_name.id_string) defns) defns;
        Format.printf "\tEnd module %s@." id
      ) res;
      Format.printf "End MM@.";
*)
    res

let () = Env.register_format coma_language "coma" ["coma"] read_channel_coma
  ~desc:"Continuation Machine language"

let make_config env ctx_mod =
  let (ctx_std, _, conf_pm_std) = read_coma_module env ["coma"] "Std" in
  let (ctx_lst, _, conf_pm_lst) = read_coma_module env ["coma"] "List" in

  let conf_kn_std = Coma_logic.c_getkn ctx_std in
  let conf_kn_lst = Coma_logic.c_getkn ctx_lst in
  let conf_kn_mod = Coma_logic.c_getkn ctx_mod in

  Coma_interp.{
    conf_pm_std;
    conf_kn_std;
    conf_pm_lst;
    conf_kn_lst;
    conf_kn_mod;
  }

let pp_context fmt _c =
  Format.fprintf fmt "@[ <context?> @]"

let pp_defs fmt (hs,d) =
  Format.fprintf fmt "@[<hv 2>{ %s ->@ %a }@]"
    hs.hs_name.Ident.id_string PPraw.pp_def d


let debug_coma_print_asts =
  Debug.register_flag "coma_print_ast"
    ~desc:"Display internal ASTs of coma handlers"

let coma_run_handler why3_env mm modu handler =
  try
    let ctx_mod,defs,_pmod = Mstr.find modu mm in
    let config = make_config why3_env ctx_mod in
    Debug.dprintf debug_coma_print_asts
      "@[<hv 0>About to execute handler `%s` of module `%s`@ from context %a@ and the following definitions@ @[%a@]@]@."
      handler modu
      pp_context ctx_mod
      (Pp.print_list Pp.newline pp_defs) (Mhs.bindings defs);
    let env = Coma_interp.env_from_defns why3_env config defs in
    try
      let v = Coma_interp.find_from_name handler env defs in
      match v with
      | Coma_interp.Vclosure (env,[],body) ->
          begin
            try
              let _v = Coma_interp.eval_expr body !env in
              ()
            with Coma_interp.Eval_error (hname, e) ->
              Format.eprintf "Evaluation error : %s @." (Coma_interp.string_of_error hname e)
          end
      | Coma_interp.Vclosure (_env,_params,_body) -> assert false
      | _ -> assert false
    with Not_found ->
      Format.eprintf "Could not find handler `%s`@." handler

  with Not_found ->
    Format.eprintf "Could not find module `%s`@." modu

let coma_run env path f main_entry =
  let c = open_in f in
  let mm = read_channel_coma env path f c in
  match Strings.split '.' main_entry with
  | [modu;handler] -> coma_run_handler env mm modu handler
  | [handler] -> coma_run_handler env mm "Coma" handler
  | _ ->
      Format.eprintf "Expected <module name>.<handler name> as argument, got `%s`@." main_entry



let () = Whyconf.register_coma_interpreter coma_run
