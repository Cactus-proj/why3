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
  | PSloop of term * term * pstmt
  | PSblock of pstmt list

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

type prog = Coma.use list * pstmt

type cont = { k : Coma.pexpr ; b : Coma.pexpr ; c : Coma.pexpr }

let mk_coma_expr ?(loc=Loc.dummy_position) e = Coma.{
  pexpr_desc = e;
  pexpr_loc  = loc;
}

let idout    = Ptree_helpers.ident "out"
let idloop   = Ptree_helpers.ident "loop"
let idif     = Ptree_helpers.ident "if"
let idhalt   = Ptree_helpers.ident "halt"
let idfail   = Ptree_helpers.ident "fail"
let idunlist = Ptree_helpers.ident "unList"

let pty_bool    = PTtyapp (Qident (Ptree_helpers.ident "bool"),[])
let pty_int     = PTtyapp (Qident (Ptree_helpers.ident "int"), [])
let pty_list t  = PTtyapp (Qident (Ptree_helpers.ident "list"),[t])
let pty_intlist = pty_list pty_int

let not_term e   = Ptree_helpers.term (Tnot e)

let iff   = mk_coma_expr (Coma.PEsym idif)
let hout  = mk_coma_expr (Coma.PEsym idout)
let hloop = mk_coma_expr (Coma.PEsym idloop)

let halt = mk_coma_expr (Coma.PEsym idhalt)
let fail = mk_coma_expr (Coma.PEsym idfail)

let cont0 = { k = halt ; b = fail ; c = fail }

let def ?(loc=Loc.dummy_position) n w pl b =
  Coma.{
    pdefn_loc = loc ;
    pdefn_desc = {
      pdefn_name = n ;
      pdefn_writes = w ;
      pdefn_params = pl ;
      pdefn_body = b } }

let (>>)  e d  = Coma.PEdef (e, true, [d])
let (>>>) e dl = Coma.PEdef (e, false, dl)
let (--)  e t  = Coma.PEapp (e, t)

let (>>!)  e d  = mk_coma_expr (e >> d)
let (>>>!) e dl = mk_coma_expr (e >>> dl)
let (--!)  e t  = mk_coma_expr (e -- t)
let (!)    e    = mk_coma_expr (e)

let haltdef = def idhalt [] [] (mk_coma_expr Coma.PEany)
let faildef = def idfail [] [] (mk_coma_expr (Coma.PEcut (Ptree_helpers.term Tfalse, halt)))

let ifdef =
  let idthen = Ptree_helpers.ident "then" in
  let idelse = Ptree_helpers.ident "else" in
  let idq    = Ptree_helpers.ident "q" in
  let bool_q = Ptree_helpers.term (Tident (Qident idq)) in
  let hthen  = mk_coma_expr (Coma.PEsym idthen) in
  let helse  = mk_coma_expr (Coma.PEsym idelse) in
  let d =
     !Coma.PEany
     >>! def idthen [] [] (mk_coma_expr (Coma.PEcut (bool_q, !(Coma.PEbox hthen))))
     >>! def idelse [] [] (mk_coma_expr (Coma.PEcut (not_term bool_q, !(Coma.PEbox helse))))
  in
  def idif [] [Coma.PPv (idq,pty_bool); Coma.PPc (idthen,[],[]); Coma.PPc (idelse,[],[])] d

let parse_str str =
  let lb = Lexing.from_string str in
  Why3.Lexer.parse_term lb

let cut phi e = Coma.PEcut (phi, e)

let idocons = Ptree_helpers.ident "onCons"
let idonil  = Ptree_helpers.ident "onNil"
let idl     = Ptree_helpers.ident "l"
let idhd    = Ptree_helpers.ident "hd"
let idtl    = Ptree_helpers.ident "tl"
let hcons = !(Coma.PEsym idocons)
let hnil  = !(Coma.PEsym idonil)
let paramCons = [Coma.PPv (idhd, pty_int); Coma.PPv (idtl, pty_intlist)]
let phd = Coma.PAv (parse_str "hd")
let ptl = Coma.PAv (parse_str "tl")

let unListdef =
  let defOnCons = def idocons [] paramCons
      (!(cut (parse_str "l = Cons hd tl")
           !(Coma.PEbox (hcons --! phd --! ptl)))) in
  let defOnNil =  def idonil [] [] (!(cut (parse_str "l = Nil") !(Coma.PEbox hnil))) in
  let d =
     !Coma.PEany
     >>! defOnCons
     >>! defOnNil
  in
  def idunlist [] [Coma.PPv (idl,pty_intlist); Coma.PPc (idocons,[],paramCons); Coma.PPc (idonil,[],[])] d

module S = Set.Make (struct
    type t = ident
    let compare i1 i2 = String.compare i1.id_str i2.id_str
  end)

let rec track {pstmt_desc=s;_} = match s with
  | PSlet _ | PSmatch _
  | PShalt | PSskip | PSbreak | PScontinue | PScut _ -> S.empty
  | PSite (_, i1, i2) -> S.union (track i1) (track i2)
  | PSset (v, t)      -> S.singleton v
  | PSloop (_,_, s)   -> track s
  | PSblock b ->
      List.fold_left (fun acc e -> S.union acc (track e)) S.empty b

let rec comaiser {pstmt_desc=s;pstmt_loc=loc} cont = match s with
  | PShalt     -> halt
  | PSskip     -> cont.k
  | PSbreak    -> cont.b
  | PScontinue -> cont.c
  | PScut phi  -> mk_coma_expr ~loc (Coma.PEcut (phi, cont.k))
  | PSite (c, i1, i2) ->
      let w = S.union (track i1) (track i2) |> S.to_seq |> List.of_seq in
      let d = def ~loc idout w [] (mk_coma_expr ~loc (Coma.PEwox cont.k)) in
      let i1 = !(Coma.PElam ([], comaiser i1 { cont with k = hout })) in
      let i2 = !(Coma.PElam ([], comaiser i2 { cont with k = hout })) in
      let e = iff --! Coma.PAv c --! Coma.PAc i1 --! Coma.PAc i2 in
      e >>! d
  | PSlet (v, t, ty) -> mk_coma_expr ~loc (Coma.PElet (cont.k, [v,t,ty,true]))
  | PSset (v, t) -> mk_coma_expr ~loc (Coma.PEset (cont.k, [v,t]))
  | PSmatch (hd, tl, t) -> assert false
  | PSloop (c, phi, i) ->
      let w = track i |> S.to_seq |> List.of_seq in
      let i1 = !(Coma.PElam ([], comaiser i { k = hloop ; b = hout ; c = hloop })) in
      let i2 = !(Coma.PElam ([], mk_coma_expr (Coma.PEsym idout))) in
      let e = !((! (iff -- Coma.PAv c) -- Coma.PAc i1)) -- (Coma.PAc i2) in
      let loop_body = mk_coma_expr ~loc (Coma.PEcut (phi, !(Coma.PEbox (!e)))) in
      let loop_def = def idloop w [] loop_body in
      let out_def = def idout w [] (!(Coma.PEwox cont.k)) in
      !(Coma.PEsym idloop)
      >>>! [loop_def; out_def]
  | PSblock [] -> cont.k
  | PSblock (h::t) ->
      let ct = comaiser {pstmt_desc = PSblock t; pstmt_loc = h.pstmt_loc} cont in
      comaiser h { cont with k = ct }

let comaiser s =
  ! (Coma.PEbox (comaiser s cont0))
  >>>! [unListdef; ifdef; faildef; haltdef]
