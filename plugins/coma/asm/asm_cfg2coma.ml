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

let idgen str =
  let r = ref 0 in
  fun () ->
    incr r;
    mk_id (str ^ (string_of_int !r))

let idif     = mk_id "if"
let idhalt   = mk_id "halt"
let idfail   = mk_id "fail"

let pty_bool    = PTtyapp (Qident (mk_id "bool"),[])
let pty_reg64   = PTtyapp (Qident (mk_id "reg64"),[])
let pty_flags   = PTtyapp (Qident (mk_id "flags"),[])
let pty_int     = PTtyapp (Qident (mk_id "int"), [])
let pty_list t  = PTtyapp (Qident (mk_id "list"),[t])
let pty_listint = pty_list pty_int

let cut   p e  = Coma_syntax.PEcut ([p, true], e)
let sym   h    = Coma_syntax.PEsym (h)
let lam   p e  = Coma_syntax.PElam (p, e)
let (>>)  e d  = Coma_syntax.PEdef (e, true, [d])
let (>>>) e dl = Coma_syntax.PEdef (e, false, dl)
let (--)  e t  = Coma_syntax.PEapp (e, t)

let (>>!)  e d     = mk_coma_expr (e >> d)
let (>>>!) e dl    = mk_coma_expr (e >>> dl)
let (--!)  e (t,loc) = mk_coma_expr (e -- t) ~loc
let esym   h       = mk_coma_expr (sym (Ptree.Qident h))
let elam   p e     = mk_coma_expr (lam p e)
let (!)    (e,loc) = mk_coma_expr (e) ~loc

let hif     = esym idif
let hid id  = esym id
let hhalt   = esym idhalt
let hfail   = esym idfail

let def ?(loc=Loc.dummy_position) n w pl b =
  Coma_syntax.{
    pdefn_loc = loc ;
    pdefn_desc = {
      pdefn_name = n ;
      pdefn_writes = w ;
      pdefn_params = pl ;
      pdefn_body = b } }

let annot_str str t =
  let attr = (ATstr (Ident.create_attribute str)) in
  { t with term_desc = Tattr (attr, t)}

let annot_inv    t = annot_str "expl:invariant" t
let annot_assert t = annot_str "expl:assertion" t

let haltdef =
  def idhalt [] []
      !(Coma_syntax.PEany, Loc.dummy_position)
let faildef =
  def idfail [] []
      !(cut (Ptree_helpers.term Tfalse)
           !(Coma_syntax.PEbox hhalt, Loc.dummy_position),
        Loc.dummy_position)

let ifdef =
  let idthen = mk_id "then" in
  let idelse = mk_id "else" in
  let idq    = mk_id "q" in
  let bool_q = id2term idq in
  let hthen  = esym idthen in
  let helse  = esym idelse in
  let d =
     ! (Coma_syntax.PEany, Loc.dummy_position)
     >>! def idthen [] [] !((cut bool_q
                               !(Coma_syntax.PEbox hthen, Loc.dummy_position)), Loc.dummy_position)
     >>! def idelse [] [] !((cut (Ptree_helpers.term (Tnot bool_q))
                               !(Coma_syntax.PEbox helse, Loc.dummy_position)), Loc.dummy_position)
  in
  def idif [] [Coma_syntax.PPv (idq,pty_bool); Coma_syntax.PPc (idthen,[],[]); Coma_syntax.PPc (idelse,[],[])] d

let str2term str =
  let lb = Lexing.from_string str in
  Why3.Lexer.parse_term lb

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


let transl (cfg: 'instr Asm_syntax.cfg)
  (model: 'instr model)
  (get_loc: 'instr -> Loc.position)
  : Coma_syntax.pdefn list =
  let bb2def _ { bb_name; bb_code; bb_exit } acc =
    let name = mk_ident bb_name.id_string bb_name.id_loc in
    let rec mmap f last = function
      | [e] -> last e
      | h::t -> f h (mmap f last t)
      | [] -> esym (use_id "out") in
    let mk_comaset i e =
      let loc = get_loc i in
      let iname, targ, b, srcs = match model i with
        | Mins (n,t,b,s) -> n,t,b,s
        | _ -> assert false in
      let t = match targ with Some t -> t | None -> "void" in
      (* « t, fags ← iname ps ») *)
      (*  [ t     ← let r,_ = iname ps in r
          | flags ← let _,f = iname ps in f ] *)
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
        ! (Coma_syntax.PEset
            (e,
             [use_id t, _fst [term];
              use_id "flags", _snd [term]]),
            loc
          )
      else
        ! (Coma_syntax.PEset (e, [use_id t, term]), loc)
      in
    let last_expr (i: 'instr): Coma_syntax.pexpr =
      let open Format in
      match model i, bb_exit with
        | Mjmp (Jif (cond, _)), Ebranch (l1,l2) ->
            let qualid_cond = Ptree_helpers.qualid ["condition_" ^ cond] in
            let t_flags = [id2term (use_id "flags")] in
            let c = Coma_syntax.PAv (Ptree_helpers.tapp qualid_cond t_flags) in
            let _then = esym (use_id l1.id_string) in
            let _else = esym (use_id l2.id_string) in
            esym idif --! (c,                     get_loc i)
                      --! (Coma_syntax.PAc _then, get_loc i)
                      --! (Coma_syntax.PAc _else, get_loc i)
            (* if { condtion_cond } l1 l2 *)
        (* | Mjmp (J l1),            Ejump    l2   ->
            assert (l1 = l2.id_string);
            esym (use_id l2.id_string) *)
        | Mins _, Ejump l2 ->
            mk_comaset i (esym (use_id l2.id_string))
        | Mass a, Ejump l2 ->
            let cont = esym (use_id l2.id_string) in
            let false_ = Ptree_helpers.term Tfalse in
            !((cut false_ !(Coma_syntax.PEbox cont, Option.value l2.id_loc ~default:Loc.dummy_position)), Loc.dummy_position)
        | _ ->
            assert false
    in
    let code = mmap mk_comaset last_expr bb_code in
    let d = def name [] [] code in
    d :: acc
  in
  let defs = Mid.fold bb2def cfg.cfg_code [] in
  let s = mk_ident cfg.cfg_entry.id_string cfg.cfg_entry.id_loc in

  let false_ = Ptree_helpers.term Tfalse in
  let d = !((cut false_ !(Coma_syntax.PEbox (esym s >>>! defs)
                , Loc.dummy_position)), Loc.dummy_position)
          in

  let main = def (mk_ident "the'main" None) [] pl_main d in
  [haltdef; ifdef; main]


