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

let mk_id      = Ptree_helpers.ident
let id2term id = Ptree_helpers.term (Tident (Qident id))
let use_id     =
  let h = Hashtbl.create 12 in
  fun s ->
    try Hashtbl.find h s
    with Not_found ->
      let id = mk_id s in
      Hashtbl.add h s id;
      id

let idif   = mk_id "if"
let idhalt = mk_id "halt"
let idfail = mk_id "fail"

let pty_bool    = PTtyapp (Qident (mk_id "bool"),[])
let pty_reg64   = PTtyapp (Qident (mk_id "reg64"),[])
let pty_flags   = PTtyapp (Qident (mk_id "flags"),[])

let tuc   p e  = Coma_syntax.PEcut ([p, false], e)
let cut   p e  = Coma_syntax.PEcut ([p, true], e)
let box   e    = Coma_syntax.PEbox e
let sym   h    = Coma_syntax.PEsym (h)
let (>>)  e d  = Coma_syntax.PEdef (e, true, [d])
let (>>>) e dl = Coma_syntax.PEdef (e, false, dl)
let app   e t  = Coma_syntax.PEapp (e, t)

let expr  e    ~loc = mk_coma_expr e  ~loc
let edef  e d  ~loc = expr (e >> d)   ~loc
let edefs e dl ~loc = expr (e >>> dl) ~loc
let esym  h    ~loc = expr (sym (Ptree.Qident h)) ~loc
let ebox  e    ~loc = expr (box e) ~loc
let eapps e tl ~loc =
  List.fold_left (fun acc ti -> mk_coma_expr (app acc ti) ~loc) e tl

let hif     = esym idif   ~loc:Loc.dummy_position
let hid id  = esym id     ~loc:Loc.dummy_position
let hhalt   = esym idhalt ~loc:Loc.dummy_position
let hfail   = esym idfail ~loc:Loc.dummy_position
let any     = expr Coma_syntax.PEany ~loc:Loc.dummy_position
let tfalse = Ptree_helpers.term Tfalse

let def ?(loc=Loc.dummy_position) n w pl b =
  Coma_syntax.{
    pdefn_loc = loc ;
    pdefn_desc = {
      pdefn_name = n ;
      pdefn_writes = w ;
      pdefn_params = pl ;
      pdefn_body = b } }

let haltdef = def idhalt [] [] any

let faildef =
  let loc = Loc.dummy_position in
  def idfail [] [] @@
      expr (cut tfalse any) ~loc

let ifdef =
  let loc = Loc.dummy_position in
  let idthen = mk_id "then" in
  let idelse = mk_id "else" in
  let idtt   = mk_id "tt" in
  let idff   = mk_id "ff" in
  let idq    = mk_id "q"    in
  let bool_q = id2term idq  in
  let hthen  = esym idthen ~loc in
  let helse  = esym idelse ~loc in
  let tt = def idtt [] [] @@
    expr (cut bool_q (expr (Coma_syntax.PEbox hthen) ~loc)) ~loc in
  let ff = def idff [] [] @@
    expr (cut (Ptree_helpers.term (Tnot bool_q))
              (expr (Coma_syntax.PEbox helse) ~loc))
         ~loc in
  let d = edefs ~loc any [tt;ff] in
  let param = [Coma_syntax.PPv (idq,pty_bool);
               Coma_syntax.PPc (idthen,[],[]);
               Coma_syntax.PPc (idelse,[],[])] in
  def idif [] param d


let str2term str =
  let lb = Lexing.from_string str in
  let p = Asm_x86_logic_lexer.parse_channel "" lb in
  Asm_x86_logic_syntax.term p

let mk_ident s l = {
  id_str = s ;
  id_ats = [] ;
  id_loc = Option.value l ~default:Loc.dummy_position;
}

let pl_main =
  [
    Coma_syntax.PPr(use_id "rax", pty_reg64);
    Coma_syntax.PPr(use_id "rbx", pty_reg64);
    Coma_syntax.PPr(use_id "rcx", pty_reg64);
    Coma_syntax.PPr(use_id "rdx", pty_reg64);
    Coma_syntax.PPr(use_id "rsi", pty_reg64);
    Coma_syntax.PPr(use_id "rdi", pty_reg64);
    Coma_syntax.PPr(use_id "rbp", pty_reg64);
    Coma_syntax.PPr(use_id "rsp", pty_reg64);
    Coma_syntax.PPr(use_id "r8",  pty_reg64);
    Coma_syntax.PPr(use_id "r9",  pty_reg64);
    Coma_syntax.PPr(use_id "r10", pty_reg64);
    Coma_syntax.PPr(use_id "r11", pty_reg64);
    Coma_syntax.PPr(use_id "r12", pty_reg64);
    Coma_syntax.PPr(use_id "r13", pty_reg64);
    Coma_syntax.PPr(use_id "r14", pty_reg64);
    Coma_syntax.PPr(use_id "r15", pty_reg64);
    Coma_syntax.PPr(use_id "void", pty_reg64);
    Coma_syntax.PPr(use_id "flags", pty_flags);
    Coma_syntax.PPc(use_id "out", [], []);
  ]


let transl (cfg: 'instr Asm_syntax.cfg) (model: 'instr model)
  (get_loc: 'instr -> Loc.position)
  : Coma_syntax.pdefn list =
  let bb2def _ { bb_name; bb_code; bb_exit } acc =
    let name = mk_ident bb_name.id_string bb_name.id_loc in
    let rec mmap f last = function
      | [e] ->
          Format.printf "++++ « %a » @." (Asm_x86_syntax.PP.text_instr false) e;
          last e
      | h::t ->
          Format.printf "« %a » @\n" (Asm_x86_syntax.PP.text_instr false) h;
          f h (mmap f last t)
      | [] -> esym ~loc:Loc.dummy_position (use_id "out") in
    let mk_comaset i e =
      let loc = get_loc i in
      match model i with
      | Mins (iname, targ, b, srcs) ->
          let t = match targ with Some t -> t | None -> "void" in
          let ps =
            List.map (function
              | MOreg r -> Ptree_helpers.tvar ~loc (Qident (use_id r))
              | MOimm i -> Ptree_helpers.tconst ~loc i)
            srcs in
          let iname = Qident (use_id iname) in
          let _fst l = Ptree_helpers.tapp ~loc (Ptree_helpers.qualid ["fst"]) l in
          let _snd l = Ptree_helpers.tapp ~loc (Ptree_helpers.qualid ["snd"]) l in
          let term = Ptree_helpers.tapp ~loc iname ps in
          if b then
            expr (Coma_syntax.PEset (e,
                   [use_id t, _fst [term]; use_id "flags", _snd [term]]))
                ~loc
          else
            expr (Coma_syntax.PEset (e, [use_id t, term]))
                ~loc
      | Mlog (Lassert  s) ->
          let t = str2term s in
          expr (cut t e) ~loc
      | Mlog (Lassume  s) ->
          let t = str2term s in
          expr (tuc t e) ~loc
      | Mlog (Linvariant s) ->
          let t = str2term s in
          expr (cut t (ebox e ~loc)) ~loc
      | _ ->
          assert false in
    let last_expr i =
      let loc = get_loc i in
      match model i, bb_exit with
      | Mjmp (Jif (cond, _)), Ebranch (l1,l2) ->
          let qualid_cond = Ptree_helpers.qualid ["condition_" ^ cond] in
          let t_flags = [id2term (use_id "flags")] in
          let c = Coma_syntax.PAv (Ptree_helpers.tapp qualid_cond t_flags) in
          let _then = esym (use_id l1.id_string) ~loc in
          let _else = esym (use_id l2.id_string) ~loc in
          eapps (esym ~loc idif) ~loc
            [ c; Coma_syntax.PAc _then; Coma_syntax.PAc _else ]
      | Mins _, Ejump l2 ->
          mk_comaset i (esym ~loc (use_id l2.id_string))
      | Mlog (Lassert i), Ejump l2 ->
          let t = str2term i in
          let cont = esym (use_id l2.id_string) ~loc in
          expr (cut t cont) ~loc
      | Mlog (Lassume i), Ejump l2 ->
          let t = str2term i in
          let cont = esym (use_id l2.id_string) ~loc in
          expr (tuc t cont) ~loc
      | Mlog (Linvariant i), Ejump l2 ->
          let t = str2term i in
          let cont = esym (use_id l2.id_string) ~loc in
          expr (cut t (ebox cont ~loc)) ~loc
      | Mlog (Lassert s), Ehalt loc ->
          let t = str2term s in
          let cont = esym (use_id "out") ~loc in
          expr (cut t cont) ~loc
      | _ ->
          Format.printf "@\n « %a » @." (Asm_x86_syntax.PP.text_instr false) i;
          assert false
    in
    let code = mmap mk_comaset last_expr bb_code in
    let d = def name [] [] code in
    d :: acc
  in
  let defs = Mid.fold bb2def cfg.cfg_code [] in
  let s = mk_ident cfg.cfg_entry.id_string cfg.cfg_entry.id_loc in
  let loc = Loc.dummy_position in
  (* let false_ = Ptree_helpers.term Ttrue in *)
  let d = ebox (edefs ~loc (esym ~loc s) defs) ~loc in
  (* let d = expr ~loc (cut false_ d) in *)
  (* let d = edefs ~loc (esym ~loc s) defs in *)
  let out = def (use_id "out") [] [] (
    ebox ~loc (esym ~loc (use_id "out"))
  ) in
  let d = edef ~loc d out in
  let main = def (mk_ident "the'main" None) [] pl_main d in
  [haltdef; ifdef; main]


