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
open Ptree
module Coma = Coma_syntax

type pstmt = {
  pstmt_desc : pstmt_desc;
  pstmt_loc  : Loc.position;
}

and pstmt_desc =
  | PShalt
  | PScontinue
  | PSbreak
  | PSskip
  | PScut of term
  | PSlet of ident * term * pty
  | PSmatch of ident * ident * term
  | PSset of ident * term
  | PSite of term * pstmt * pstmt
  | PSloop of term * term list * pstmt
  | PSblock of pstmt list

type prec = term list
type params = (ident * pty) list
type prog = Coma.use list * params * prec * pstmt

let rec pp_stmt fmt {pstmt_desc=s} = let open Format in match s with
  | PShalt -> fprintf fmt "halt"
  | PScontinue -> fprintf fmt "continue"
  | PSbreak -> fprintf fmt "break"
  | PSskip -> fprintf fmt "skip"
  | PScut _ -> fprintf fmt "assert {}"
  | PSlet (i, _, _) -> fprintf fmt "let %s = {}" i.id_str
  | PSset (i, _) -> fprintf fmt "let %s = {}" i.id_str
  | PSmatch (i1, i2, _) -> fprintf fmt "let %s,%s = {}" i1.id_str i2.id_str
  | PSite (_, t, e) -> fprintf fmt "if {} then@\n  @[%a@]@\nelse@\n  @[%a@]" pp_stmt t pp_stmt e
  | PSloop (_, _, e) -> fprintf fmt "while {} invariant {} do@\n  @[%a@]@\ndone" pp_stmt e
  | PSblock b ->
      let pp_sep fmt () = fprintf fmt ";@\n" in
      fprintf fmt "@[<v>%a@]" (pp_print_list ~pp_sep pp_stmt) b

type cont = { k : Coma.pexpr ; b : Coma.pexpr ; c : Coma.pexpr }

let mk_coma_expr ?(loc=Loc.dummy_position) e = Coma.{
  pexpr_desc = e;
  pexpr_loc  = loc;
}

let mk_id      = Ptree_helpers.ident
let id2term id = Ptree_helpers.term (Tident (Qident id))

let idgen str =
  let r = ref 0 in
  fun () ->
    incr r;
    mk_id (str ^ (string_of_int !r))

let idout    = idgen "out"
let idloop   = idgen "loop"
let idif     = mk_id "if"
let idhalt   = mk_id "halt"
let idfail   = mk_id "fail"
let idunlist = mk_id "unList"

let pty_bool    = PTtyapp (Qident (mk_id "bool"),[])
let pty_int     = PTtyapp (Qident (mk_id "int"), [])
let pty_list t  = PTtyapp (Qident (mk_id "list"),[t])
let pty_listint = pty_list pty_int

let cut   p e  = Coma.PEcut (p, e)
let sym   h    = Coma.PEsym (h)
let lam   p e  = Coma.PElam (p, e)
let (>>)  e d  = Coma.PEdef (e, true, [d])
let (>>>) e dl = Coma.PEdef (e, false, dl)
let (--)  e t  = Coma.PEapp (e, t)

let (>>!)  e d  = mk_coma_expr (e >> d)
let (>>>!) e dl = mk_coma_expr (e >>> dl)
let (--!)  e t  = mk_coma_expr (e -- t)
let esym   h    = mk_coma_expr (sym h)
let elam   p e  = mk_coma_expr (lam p e)
let (!)    e    = mk_coma_expr (e)

let hif     = esym idif
let hid id  = esym id
let hunlist = esym idunlist
let hhalt   = esym idhalt
let hfail   = esym idfail

let def ?(loc=Loc.dummy_position) n w pl b =
  Coma.{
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

let haltdef = def idhalt [] [] !(Coma.PEany)
let faildef = def idfail [] [] !(cut (Ptree_helpers.term Tfalse) !(Coma.PEbox hhalt))

let ifdef =
  let idthen = mk_id "then" in
  let idelse = mk_id "else" in
  let idq    = mk_id "q" in
  let bool_q = id2term idq in
  let hthen  = esym idthen in
  let helse  = esym idelse in
  let d =
     !Coma.PEany
     >>! def idthen [] [] !(cut bool_q !(Coma.PEbox hthen))
     >>! def idelse [] [] !(cut (Ptree_helpers.term (Tnot bool_q)) !(Coma.PEbox helse))
  in
  def idif [] [Coma.PPv (idq,pty_bool); Coma.PPc (idthen,[],[]); Coma.PPc (idelse,[],[])] d

let str2term str =
  let lb = Lexing.from_string str in
  Why3.Lexer.parse_term lb

let idl   = mk_id "l"
let idhd  = mk_id "hd"
let idtl  = mk_id "tl"
let paramCons = [Coma.PPv (idhd, pty_int); Coma.PPv (idtl, pty_listint)]

let unListdef =
  let idocons = mk_id "onCons" in
  let idonil  = mk_id "onNil" in
  let hcons = esym idocons in
  let hnil  = esym idonil in
  let phd = Coma.PAv (str2term "hd") in
  let ptl = Coma.PAv (str2term "tl") in
  let defOnCons = def idocons [] paramCons
      (!(cut (str2term "l = Cons hd tl")
            !(Coma.PEbox (hcons --! phd --! ptl)))) in
  let defOnNil = def idonil [] [] (!(cut (str2term "l = Nil") !(Coma.PEbox hnil))) in
  let d =
     !Coma.PEany
     >>! defOnCons
     >>! defOnNil in
  def idunlist
      []
      [ Coma.PPv (idl,pty_listint);
        Coma.PPc (idocons,[],paramCons);
        Coma.PPc (idonil,[],[])]
      d

module S = Set.Make (struct
    type t = ident
    let compare i1 i2 = String.compare i1.id_str i2.id_str
  end)

let rec track {pstmt_desc=s;_} = match s with
  | PSlet _
  | PSmatch _
  | PShalt | PSskip | PSbreak | PScontinue | PScut _ -> S.empty
  | PSite (_, i1, i2) -> S.union (track i1) (track i2)
  | PSset (v, _t)      -> S.singleton v
  | PSloop (_,_, s)   -> track s
  | PSblock b ->
      let set, _bb = List.fold_left (fun (acc, bounded) e ->
          match e.pstmt_desc with
          | PSlet (id,_,_) ->
             acc, S.union bounded (S.singleton id)
          | _ -> S.union acc (S.diff (track e) bounded), bounded) (S.empty, S.empty) b
      in set

let load_list = ref false
let is_list pty = match pty with
  | PTtyapp (Qident list, [PTtyapp (Qident int, [])])
      when list.id_str = "list" && int.id_str = "int" -> true
  | _ -> false

let rec comaiser {pstmt_desc=s;pstmt_loc=loc} cont = match s with
  | PShalt     -> hhalt
  | PSskip     -> cont.k
  | PSbreak    -> cont.b
  | PScontinue -> cont.c
  | PScut phi  -> mk_coma_expr ~loc (cut (annot_assert phi) cont.k)
  | PSite (c, i1, i2) ->
      let w = S.union (track i1) (track i2) |> S.to_seq |> List.of_seq in
      let idout = idout () in
      let d = def ~loc idout w [] (mk_coma_expr ~loc (Coma.PEwox cont.k)) in
      let i1 = elam [] (comaiser i1 { cont with k = hid idout }) in
      let i2 = elam [] (comaiser i2 { cont with k = hid idout }) in
      let e = hif --! Coma.PAv c --! Coma.PAc i1 --! Coma.PAc i2 in
      e >>! d
  | PSlet (v, t, pty) ->
      if is_list pty then load_list := true;
      mk_coma_expr ~loc (Coma.PElet (cont.k, [v,t,pty,true]))
  | PSset (v, t) -> mk_coma_expr ~loc (Coma.PEset (cont.k, [v,t]))
  | PSmatch (hd, tl, t) ->
      load_list := true;
      let hdv = hd, id2term idhd, pty_int, true in
      let tlv = tl, id2term idtl, pty_listint, true in
      let cons = elam paramCons !(Coma.PElet ((cont.k), [hdv; tlv])) in
      let abs  = elam []         (esym idfail) in
      hunlist --! Coma.PAv t --! Coma.PAc cons --! Coma.PAc abs
  | PSloop (c, phi, i) ->
      let w = track i |> S.to_seq |> List.of_seq in
      let idout = idout () in
      let idloop = idloop () in
      let i1 = elam [] (comaiser i { k = hid idloop ; b = hid idout ; c = hid idloop }) in
      let i2 = elam [] (esym idout) in
      let e = hif --! Coma.PAv c --! Coma.PAc i1 --! Coma.PAc i2 in
      let phi = List.map annot_inv phi in
      let loop_body = mk_coma_expr ~loc (List.fold_right (fun e acc -> cut e !acc) phi (Coma.PEbox e)) in
      let loop_def = def idloop w [] loop_body in
      let out_def = def idout w [] (!(Coma.PEwox cont.k)) in
      esym idloop
      >>>! [loop_def; out_def]
  | PSblock [] -> cont.k
  | PSblock (h::t) ->
      let ct = comaiser {pstmt_desc = PSblock t; pstmt_loc = h.pstmt_loc} cont in
      comaiser h { cont with k = ct }


let comaiser assumes s =
  let cont_init = { k = hhalt ; b = hfail ; c = hfail } in
  let prog = Coma.PEbox (comaiser s cont_init) in
  let annotated_prog = List.fold_right (fun e acc -> cut e !acc) assumes prog in
  let defs = if load_list.contents
    then [unListdef; ifdef; faildef; haltdef]
    else            [ifdef; faildef; haltdef] in
  ! annotated_prog
  >>>! defs

