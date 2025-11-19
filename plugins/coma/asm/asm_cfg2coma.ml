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
open Asm_model

let dloc = Loc.dummy_position

let mk_coma_expr ?(loc=dloc) e =
  Coma_syntax.{ pexpr_desc = e; pexpr_loc  = loc; }

let oloc l = Option.value ~default:dloc l

let mk_id      = Ptree_helpers.ident
let id2term id = Ptree_helpers.term (Tident (Qident id))
let use_id =
  let h = Hashtbl.create 12 in
  fun s ->
    try Hashtbl.find h s
    with Not_found ->
      let id = mk_id s in
      Hashtbl.add h s id;
      id

let idif = use_id "if"

(* let tany =
  Ptree_helpers.tapp
  (Ptree_helpers.qualid ["any_reg64"])
  [Ptree_helpers.term (Ttuple [])] *)

let pty_reg64 = PTtyapp (Qident (use_id "reg64"),[])
let pty_flags = PTtyapp (Qident (use_id "flags"),[])

let box   e    = Coma_syntax.PEbox  e
let set   e sl = Coma_syntax.PEset (e, sl)
let llet  e ll = Coma_syntax.PElet (e, ll)
let sym   h    = Coma_syntax.PEsym (h, None)
let (>>)  e d  = Coma_syntax.PEdef (e, true, [d])
let (>>>) e dl = Coma_syntax.PEdef (e, false, dl)
let app   e t  = Coma_syntax.PEapp (e, t)
let tuc   p e  = Coma_syntax.PEcut ([p, false], e)
let cut   p e  = Coma_syntax.PEcut ([p, true], e)

let expr  e    ~loc = mk_coma_expr e   ~loc
let eset  e sl ~loc = expr (set e sl)  ~loc
let elet  e ll ~loc = expr (llet e ll) ~loc
let edef  e d  ~loc = expr (e >> d)    ~loc
let edefs e dl ~loc = expr (e >>> dl)  ~loc
let esym  h    ~loc = expr (sym (Ptree.Qident h)) ~loc
let ebox  e    ~loc = expr (box e) ~loc
let eapps e tl ~loc =
  List.fold_left (fun acc ti -> mk_coma_expr (app acc ti) ~loc) e tl

let any = expr Coma_syntax.PEany ~loc:dloc

let def ?(loc=dloc) n w pl b =
  Coma_syntax.{
    pdefn_loc = loc;
    pdefn_desc = {
      pdefn_name = n;
      pdefn_writes = w;
      pdefn_params = pl;
      pdefn_body = b } }

let simpl_def ?(loc=dloc) n b = def ~loc n [] [] b

let _ifdef =
  let pty_bool  = PTtyapp (Qident (use_id "bool"), []) in
  let loc = dloc in
  let idthen = use_id "then" in
  let idelse = use_id "else" in
  let idq    = use_id "q"    in
  let bool_q = id2term idq  in
  let hthen  = esym idthen ~loc in
  let helse  = esym idelse ~loc in
  let tt = simpl_def (use_id "tt") @@
    expr (cut bool_q (expr (Coma_syntax.PEbox hthen) ~loc)) ~loc in
  let ff = simpl_def (mk_id "ff") @@
    expr (cut (Ptree_helpers.term (Tnot bool_q))
              (expr (Coma_syntax.PEbox helse) ~loc))
         ~loc in
  let d = edefs ~loc any [tt;ff] in
  let param = [Coma_syntax.PPv (idq,pty_bool);
               Coma_syntax.PPc (idthen,[],[]);
               Coma_syntax.PPc (idelse,[],[])] in
  def idif [] param d

let idout   = use_id "out"
let idflags = use_id "flags"

let pl_main = [
  Coma_syntax.PPr(use_id "rax",   pty_reg64);
  Coma_syntax.PPr(use_id "rbx",   pty_reg64);
  Coma_syntax.PPr(use_id "rcx",   pty_reg64);
  Coma_syntax.PPr(use_id "rdx",   pty_reg64);
  Coma_syntax.PPr(use_id "rsi",   pty_reg64);
  Coma_syntax.PPr(use_id "rdi",   pty_reg64);
  Coma_syntax.PPr(use_id "rbp",   pty_reg64);
  Coma_syntax.PPr(use_id "rsp",   pty_reg64);
  Coma_syntax.PPr(use_id "r8",    pty_reg64);
  Coma_syntax.PPr(use_id "r9",    pty_reg64);
  Coma_syntax.PPr(use_id "r10",   pty_reg64);
  Coma_syntax.PPr(use_id "r11",   pty_reg64);
  Coma_syntax.PPr(use_id "r12",   pty_reg64);
  Coma_syntax.PPr(use_id "r13",   pty_reg64);
  Coma_syntax.PPr(use_id "r14",   pty_reg64);
  Coma_syntax.PPr(use_id "r15",   pty_reg64);
  Coma_syntax.PPr(idflags,        pty_flags);
  Coma_syntax.PPc(idout,   [], []) ]

let add_lets ~loc e =
  let f = function
    | Coma_syntax.PPr (id, pty) ->
        Some (use_id (id.id_str ^ "0"), id2term id, pty, false)
    | _ -> None
  in
  elet ~loc e (List.filter_map f pl_main)

type tt = J of Coma_syntax.pexpr * Coma_syntax.pexpr
        | C of Coma_syntax.pexpr

let inverse dominator cfg =
  let childrens = Hid.create 12 in
  Mid.iter (fun i _ ->
            if not (Ident.id_equal i cfg.cfg_entry) then begin
               let di = dominator i in
               let l = try Hid.find childrens di with Not_found -> [] in
              Hid.replace childrens di (i :: l) end) cfg.cfg_code;
  childrens

let transl
  (cfg: 'instr Asm_syntax.cfg) (dominator: ident -> ident)
  (model: 'instr model) str2term (get_loc: 'instr -> Loc.position)
  : Coma_syntax.pdefn list
= let ex ~loc i cont =
    match model i with
    | Mins (iname, targ, b, srcs) ->
        let ps = List.map (function
          | MOreg r -> Ptree_helpers.tvar ~loc (Qident (use_id r))
          | MOimm i -> Ptree_helpers.tconst ~loc i) srcs in
        let iname_r = Qident (use_id (iname ^ "_res")) in
        let iname_f = Qident (use_id (iname ^ "_flags")) in
        let term_res = Ptree_helpers.tapp ~loc iname_r ps in
        let term_flags = Ptree_helpers.tapp ~loc iname_f ps in
        let [@warning "-8"] C cont = cont in
        begin match targ, b with
        | Some t, true ->
            eset cont [use_id t, term_res; idflags, term_flags] ~loc
        | Some t, false ->
            eset cont [use_id t, term_res] ~loc
        | None, true ->
            eset cont [idflags, term_res] ~loc
        | _ -> failwith "unreachable"
        end
    | Mjmp (Jif (cond, _)) ->
        let [@warning "-8"] J (tt,ff) = cont in
        let qualid_cond = Ptree_helpers.qualid ["condition_" ^ cond] in
        let t_flags = [id2term idflags] in
        let c = Coma_syntax.PAv (Ptree_helpers.tapp qualid_cond t_flags) in
        eapps (esym ~loc idif) ~loc
          [ c; Coma_syntax.PAc tt; Coma_syntax.PAc ff ]
    (* | Mlog (Lhavoc s) -> (* TODO *)
        let cont = match cont with C c -> c | _ -> assert false in
        let mk_any r =
          mk_id Asm_x86_logic_syntax.(r.reg_name),
          tany in
        let sets = List.map mk_any (parse_reglist s) in
        eset cont sets ~loc *)
    | Mlog (Lassert s) ->
        let [@warning "-8"] C cont = cont in
        let t = str2term ~loc s in
        expr (cut t cont) ~loc
    | Mlog (Lassume s) ->
        let [@warning "-8"] C cont = cont in
        let t = str2term ~loc s in
        expr (tuc t cont) ~loc
    | Mlog (Linvariant s) ->
        let [@warning "-8"] C cont = cont in
        let t = str2term ~loc s in
        expr (cut t (ebox cont ~loc)) ~loc
    | _ -> assert false in
  let bb2def { bb_name; bb_code; bb_exit } =
    let loc  = oloc bb_name.id_loc in
    let attrs = Sattr.fold_left (fun acc attr -> ATstr attr :: acc)
                  [] bb_name.id_attrs in
    let name = mk_id ~attrs bb_name.id_string ~loc in
    let cont =
      match bb_exit with
      | Ejump l2  -> C (esym (use_id l2.id_string) ~loc:(oloc l2.id_loc))
      | Ehalt loc -> C (esym idout ~loc)
      | Ebranch (l1,l2) ->
          let loc1 = oloc l1.id_loc in
          let loc2 = oloc l2.id_loc in
          J (esym (use_id l1.id_string) ~loc:loc1,
             esym (use_id l2.id_string) ~loc:loc2) in
    let rec smap = function
      | e::[] -> ex e cont         ~loc:(get_loc e)
      | e::l  -> ex e (C (smap l)) ~loc:(get_loc e)
      | []    -> let [@warning "-8"] C x = cont in x in
    simpl_def name (smap bb_code) in
  let childrens = inverse dominator cfg in
  let lab2def = Hid.create 12 in
  Mid.iter (fun i e -> Hid.add lab2def i (bb2def e)) cfg.cfg_code;
  let out = simpl_def idout (ebox ~loc:dloc (esym ~loc:dloc idout)) in
  let loc = oloc cfg.cfg_entry.id_loc in
  let s = mk_id cfg.cfg_entry.id_string ~loc in
  let defs =
    let rec f label =
      match Hid.find childrens label with
      | exception Not_found | [] -> []
      | l ->
          let defs = List.fold_left (fun acc li ->
            let defli = Hid.find lab2def li in
            Coma_syntax.{
              defli with pdefn_desc =
              { defli.pdefn_desc with pdefn_body =
                { defli.pdefn_desc.pdefn_body with pexpr_desc =
                  let e = defli.pdefn_desc.pdefn_body in
                  let rec insert e = match e.pexpr_desc with
                  | PEcut (l, ({pexpr_desc = PEbox e} as pec)) ->
                      let pec = { pec with pexpr_desc = PEdef (e, false, f li) } in
                      let pec = { pec with pexpr_desc = PEbox pec } in
                      PEcut (l, pec)
                  | PEcut (l, e) ->
                      PEcut (l, { e with pexpr_desc = insert e })
                  | _ -> PEdef (e, false, f li)
                  in
                  insert e } } } :: acc)
            [] l in
          defs
          in
    let d = Hid.find lab2def cfg.cfg_entry in
    Coma_syntax.{
      d with pdefn_desc =
      { d.pdefn_desc with pdefn_body =
        { d.pdefn_desc.pdefn_body with pexpr_desc =
          let e = d.pdefn_desc.pdefn_body in
          PEdef (e, false, f cfg.cfg_entry) } } } in
  let d = edef ~loc (ebox (edef ~loc (esym ~loc s) defs) ~loc) out in
  let d = add_lets ~loc d in
  let main = def (mk_id "the'main") [] pl_main d in
  [main]
