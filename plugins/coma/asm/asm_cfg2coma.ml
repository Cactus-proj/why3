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

let (>>!)  e d  = mk_coma_expr (e >> d)
let (>>>!) e dl = mk_coma_expr (e >>> dl)
let (--!)  e t  = mk_coma_expr (e -- t)
let esym   h    = mk_coma_expr (sym (Ptree.Qident h))
let elam   p e  = mk_coma_expr (lam p e)
let (!)    e    = mk_coma_expr (e)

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

let haltdef = def idhalt [] [] !(Coma_syntax.PEany)
let faildef = def idfail [] [] !(cut (Ptree_helpers.term Tfalse) !(Coma_syntax.PEbox hhalt))

let ifdef =
  let idthen = mk_id "then" in
  let idelse = mk_id "else" in
  let idq    = mk_id "q" in
  let bool_q = id2term idq in
  let hthen  = esym idthen in
  let helse  = esym idelse in
  let d =
     !Coma_syntax.PEany
     >>! def idthen [] [] !(cut bool_q !(Coma_syntax.PEbox hthen))
     >>! def idelse [] [] !(cut (Ptree_helpers.term (Tnot bool_q)) !(Coma_syntax.PEbox helse))
  in
  def idif [] [Coma_syntax.PPv (idq,pty_bool); Coma_syntax.PPc (idthen,[],[]); Coma_syntax.PPc (idelse,[],[])] d

let str2term str =
  let lb = Lexing.from_string str in
  Why3.Lexer.parse_term lb

let mk_ident s = {
  id_str = s ;
  id_ats = [] ;
  id_loc = Loc.dummy_position;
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
    Coma_syntax.PPr(use_id "flags", pty_flags);
    Coma_syntax.PPc(use_id "out", [], []);
  ]

type ioj =
  | Mins of string *                             (* instr name *)
            (string option * bool * string list) (* modified reg * flags? * args register *)
  | Mjmp of int (* TODO *)

type 'instr model =
  'instr -> ioj

let transl (cfg: 'instr Asm_syntax.cfg) (model: 'instr model)
  : Coma_syntax.pdefn list =
  let bb2def _ { bb_name; bb_code; bb_exit } acc =
    let name = mk_ident bb_name.id_string in
    let rec mmap (f: 'instr -> Coma_syntax.pexpr -> Coma_syntax.pexpr) last = function
      | [e] -> last e
      | h::t -> f h (mmap f last t)
      | [] -> assert false in
    let mk_comaset i e =
      let iname, (targ,b,srcs) = match model i with
        | Mins (n,s) -> n,s
        | _ -> assert false in
      match targ with
      | Some t ->
          (* « t, fags ← iname ps ») *)
          let ps = List.map (fun p -> Ptree_helpers.tvar (Qident (use_id p))) srcs in
          let iname = Qident (use_id iname)  in
          let term = Ptree_helpers.tapp iname ps in
          if b then
            ! (Coma_syntax.PEset (e, [use_id t, term; use_id "flags", term]))
          else
            ! (Coma_syntax.PEset (e, [use_id t, term]))
      | None -> assert false
      in
    let last_expr = function
      | Mins _ -> assert false
      | Mjmp _ -> failwith "TODO" (* transl JMP + write model for coma main *)
    in
    let code = mmap mk_comaset last_expr bb_code in
    let d = def name [] [] code in
    d :: acc
  in
  let defs = Mid.fold bb2def cfg.cfg_code [] in
  let s = mk_ident cfg.cfg_entry.id_string in
  let main = def (mk_ident "the'main") [] pl_main (esym s >>>! defs) in
  [haltdef; ifdef; main]


