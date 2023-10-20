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
  | PSseq of pstmt * pstmt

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
  | PSloop (_, _, _) -> assert false
  | PSseq (s1, s2) -> fprintf fmt "@[%a@];@\n@[%a@]" pp_stmt s1 pp_stmt s2
  (* | PSlet of ident * term * pty
  | PSmatch of ident * ident * term
  | PSset of ident * term
  | PSite of term * pstmt * pstmt
  | PSloop of term * term * pstmt
  | PSseq of pstmt * pstmt *)

type prog = Coma.use list * pstmt

type cont = {
  k : Coma.pexpr ;
  b : Coma.pexpr ;
  c : Coma.pexpr
}

let mk_coma_expr ?(loc=Loc.dummy_position) e = Coma.{
  pexpr_desc = e;
  pexpr_loc  = loc;
}

let idout    = Ptree_helpers.ident "out"
let idif     = Ptree_helpers.ident "if"
let idhalt   = Ptree_helpers.ident "halt"
let idfail   = Ptree_helpers.ident "fail"
let idunlist = Ptree_helpers.ident "unList"
let idthen   = Ptree_helpers.ident "then"
let idelse   = Ptree_helpers.ident "else"

let iff = mk_coma_expr (Coma.PEsym idif)
let hout = mk_coma_expr (Coma.PEsym idout)
let hthen = mk_coma_expr (Coma.PEsym idthen)
let helse = mk_coma_expr (Coma.PEsym idelse)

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

let (>>) e d = Coma.PEdef (e, true, [d])
let (>>>) e dl = Coma.PEdef (e, false, dl)
let (--) e t = Coma.PEapp (e, t)
let (!) e = Coma.PEbox e

let pty_bool = PTtyapp (Qident (Ptree_helpers.ident "bool"),[])
let tvb = Ptree_helpers.term (Tident (Qident (Ptree_helpers.ident "q")))
let vb = Ptree_helpers.ident "q"
let not_term e = Ptree_helpers.term (Tnot e)

(* let pty_int  = PTtyapp (Qident (Ptree_helpers.ident "int"), []) *)

let haltdef = def idhalt [] [] (mk_coma_expr Coma.PEany)
let faildef = def idfail [] [] (mk_coma_expr (Coma.PEcut (Ptree_helpers.term Tfalse, halt)))

let ifdef =
  let d =
       mk_coma_expr Coma.PEany
       >> def idthen [] [] (mk_coma_expr (Coma.PEcut (tvb, mk_coma_expr (!hthen))))
      |> mk_coma_expr
       >> def idelse [] [] (mk_coma_expr (Coma.PEcut (not_term tvb, mk_coma_expr (!helse))))
      |> mk_coma_expr
  in
  def idif [] [Coma.PPv (vb,pty_bool); Coma.PPc (idthen,[],[]); Coma.PPc (idelse,[],[])] d

let rec comaiser {pstmt_desc=s;pstmt_loc=loc} cont = match s with
  | PShalt     -> halt
  | PSskip     -> cont.k
  | PSbreak    -> cont.b
  | PScontinue -> cont.c
  | PScut phi  -> mk_coma_expr ~loc (Coma.PEcut (phi, cont.k))
  | PSite (c, i1, i2) ->
      let d = def ~loc idout [] [] (mk_coma_expr ~loc (Coma.PEwox cont.k)) in
      let i1 = mk_coma_expr (Coma.PElam ([], comaiser i1 { cont with k = hout })) in
      let i2 = mk_coma_expr (Coma.PElam ([], comaiser i2 { cont with k = hout })) in
      let e = mk_coma_expr ((mk_coma_expr (iff -- Coma.PAv c) -- Coma.PAc i1)) -- (Coma.PAc i2) in
      mk_coma_expr (mk_coma_expr e >> d)
  | PSseq (s1, s2) -> comaiser s1 { cont with k = comaiser s2 cont }
  | PSlet (v, t, ty) -> mk_coma_expr ~loc (Coma.PElet (cont.k, [v,t,ty,true]))
  | PSset (v, t) -> mk_coma_expr ~loc (Coma.PEset (cont.k, [v,t]))
  | PSmatch (hd, tl, t) -> assert false
  | PSloop (c, i, b) -> assert false

let comaiser s =
  ! (comaiser s cont0)
  |> mk_coma_expr
  >>> [ifdef; faildef; haltdef]
  |> mk_coma_expr
