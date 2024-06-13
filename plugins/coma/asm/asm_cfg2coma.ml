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

let mk_coma_expr ?(loc=Loc.dummy_position) e =
  Coma_syntax.{ pexpr_desc = e; pexpr_loc  = loc; }

let oloc l = Option.value ~default:Loc.dummy_position l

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

let tany =
  Ptree_helpers.tapp
  (Ptree_helpers.qualid ["any_reg64"])
  [Ptree_helpers.term (Ttuple [])]

let pty_bool  = PTtyapp (Qident (use_id "bool"), [])
let pty_reg64 = PTtyapp (Qident (use_id "reg64"),[])
let pty_flags = PTtyapp (Qident (use_id "flags"),[])

let box   e    = Coma_syntax.PEbox  e
let set   e sl = Coma_syntax.PEset (e, sl)
let sym   h    = Coma_syntax.PEsym  h
let (>>)  e d  = Coma_syntax.PEdef (e, true, [d])
let (>>>) e dl = Coma_syntax.PEdef (e, false, dl)
let app   e t  = Coma_syntax.PEapp (e, t)
let tuc   p e  = Coma_syntax.PEcut ([p, false], e)
let cut   p e  = Coma_syntax.PEcut ([p, true], e)

let expr  e    ~loc = mk_coma_expr e  ~loc
let eset  e sl ~loc = expr (set e sl) ~loc
let edef  e d  ~loc = expr (e >> d)   ~loc
let edefs e dl ~loc = expr (e >>> dl) ~loc
let esym  h    ~loc = expr (sym (Ptree.Qident h)) ~loc
let ebox  e    ~loc = expr (box e) ~loc
let eapps e tl ~loc =
  List.fold_left (fun acc ti -> mk_coma_expr (app acc ti) ~loc) e tl

let any = expr Coma_syntax.PEany ~loc:Loc.dummy_position

let def ?(loc=Loc.dummy_position) n w pl b =
  Coma_syntax.{
    pdefn_loc = loc;
    pdefn_desc = {
      pdefn_name = n;
      pdefn_writes = w;
      pdefn_params = pl;
      pdefn_body = b } }

let simpl_def ?(loc=Loc.dummy_position) n b = def ~loc n [] [] b

let ifdef =
  let loc = Loc.dummy_position in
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

let parse_reglist str =
  let lb = Lexing.from_string str in
  Asm_x86_logic_lexer.parse_reglist "" lb

let str2term str =
  let lb = Lexing.from_string str in
  let p = Asm_x86_logic_lexer.parse_channel "" lb in
  Asm_x86_logic_syntax.term p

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

type tt = J of Coma_syntax.pexpr * Coma_syntax.pexpr
        | C of Coma_syntax.pexpr


let transl (cfg: 'instr Asm_syntax.cfg) (model: 'instr model)
  (get_loc: 'instr -> Loc.position)
  : Coma_syntax.pdefn list =
  let ex ~loc i cont =
    match model i with
    | Mins (iname, targ, b, srcs) ->
        let ps = List.map (function
          | MOreg r -> Ptree_helpers.tvar ~loc (Qident (use_id r))
          | MOimm i -> Ptree_helpers.tconst ~loc i) srcs in
        let iname = Qident (use_id iname) in
        let _fst l = Ptree_helpers.tapp ~loc (Ptree_helpers.qualid ["fst"]) l in
        let _snd l = Ptree_helpers.tapp ~loc (Ptree_helpers.qualid ["snd"]) l in
        let term = Ptree_helpers.tapp ~loc iname ps in
        let cont = match cont with C c -> c | _ -> assert false in
        begin match targ, b with
        | Some t, true ->
            eset cont [use_id t, _fst [term]; idflags, _snd [term]] ~loc
        | Some t, false ->
            eset cont [use_id t, term] ~loc
        | None, true ->
            eset cont [idflags, term] ~loc
        | _ -> failwith "unreachable"
        end
    | Mjmp (Jif (cond, _)) ->
        let tt,ff = match cont with J(tt,ff) -> tt,ff | _ -> assert false in
        let qualid_cond = Ptree_helpers.qualid ["condition_" ^ cond] in
        let t_flags = [id2term idflags] in
        let c = Coma_syntax.PAv (Ptree_helpers.tapp qualid_cond t_flags) in
        eapps (esym ~loc idif) ~loc
          [ c; Coma_syntax.PAc tt; Coma_syntax.PAc ff ]
    | Mlog (Lhavoc s) ->
        let cont = match cont with C c -> c | _ -> assert false in
        let mk_any r =
          mk_id Asm_x86_logic_syntax.(r.reg_name),
          tany in
        let sets = List.map mk_any (parse_reglist s) in
        eset cont sets ~loc
    | Mlog (Lassert s) ->
        let cont = match cont with C c -> c | _ -> assert false in
        let t = str2term s in
        expr (cut t cont) ~loc
    | Mlog (Lassume s) ->
        let cont = match cont with C c -> c | _ -> assert false in
        let t = str2term s in
        expr (tuc t cont) ~loc
    | Mlog (Linvariant s) ->
        let cont = match cont with C c -> c | _ -> assert false in
        let t = str2term s in
        expr (cut t (ebox cont ~loc)) ~loc
    | _ -> assert false in
  let bb2def _ { bb_name; bb_code; bb_exit } acc =
    let loc  = oloc  bb_name.id_loc in
    let name = mk_id bb_name.id_string ~loc in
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
      | []    -> esym ~loc:Loc.dummy_position idout in
    simpl_def name (smap bb_code) :: acc in
  let defs = Mid.fold bb2def cfg.cfg_code [] in
  let loc = Loc.dummy_position in
  let out = ebox ~loc (esym ~loc idout) in
  let out = simpl_def idout out in
  let loc = oloc cfg.cfg_entry.id_loc in
  let s = mk_id cfg.cfg_entry.id_string ~loc in
  let d = edef ~loc (ebox (edefs ~loc (esym ~loc s) defs) ~loc) out in
  let main = def (mk_id "the'main") [] pl_main d in
  [main]


  (* Format.printf "« %a » @\n" (Asm_x86_syntax.PP.text_instr false) h; *)
