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
let idthen   = Ptree_helpers.ident "then"
let idelse   = Ptree_helpers.ident "else"
let q_var    = Ptree_helpers.ident "q"
let l_var    = Ptree_helpers.ident "l"

let pty_bool    = PTtyapp (Qident (Ptree_helpers.ident "bool"),[])
let pty_int     = PTtyapp (Qident (Ptree_helpers.ident "int"), [])
let pty_list t  = PTtyapp (Qident (Ptree_helpers.ident "list"),[t])
let pty_intlist = pty_list pty_int

let typof_thevar = Ptree_helpers.term (Tident (Qident q_var))
let not_term e   = Ptree_helpers.term (Tnot e)

let iff   = mk_coma_expr (Coma.PEsym idif)
let hout  = mk_coma_expr (Coma.PEsym idout)
let hloop = mk_coma_expr (Coma.PEsym idloop)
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

let (>>)  e d  = Coma.PEdef (e, true, [d])
let (>>>) e dl = Coma.PEdef (e, false, dl)
let (--)  e t  = Coma.PEapp (e, t)
let (!)   e    = Coma.PEbox e

let haltdef = def idhalt [] [] (mk_coma_expr Coma.PEany)
let faildef = def idfail [] [] (mk_coma_expr (Coma.PEcut (Ptree_helpers.term Tfalse, halt)))

let ifdef =
  let d =
     mk_coma_expr Coma.PEany
     >> def idthen [] [] (mk_coma_expr (Coma.PEcut (typof_thevar, mk_coma_expr (!hthen))))
    |> mk_coma_expr
     >> def idelse [] [] (mk_coma_expr (Coma.PEcut (not_term typof_thevar, mk_coma_expr (!helse))))
    |> mk_coma_expr
  in
  def idif [] [Coma.PPv (q_var,pty_bool); Coma.PPc (idthen,[],[]); Coma.PPc (idelse,[],[])] d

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
      let i1 = mk_coma_expr (Coma.PElam ([], comaiser i1 { cont with k = hout })) in
      let i2 = mk_coma_expr (Coma.PElam ([], comaiser i2 { cont with k = hout })) in
      let e = mk_coma_expr ((mk_coma_expr (iff -- Coma.PAv c) -- Coma.PAc i1)) -- (Coma.PAc i2) in
      mk_coma_expr (mk_coma_expr e >> d)
  | PSlet (v, t, ty) -> mk_coma_expr ~loc (Coma.PElet (cont.k, [v,t,ty,true]))
  | PSset (v, t) -> mk_coma_expr ~loc (Coma.PEset (cont.k, [v,t]))
  | PSmatch (hd, tl, t) -> assert false
  | PSloop (c, phi, i) ->
      let w = track i |> S.to_seq |> List.of_seq in
      let i1 = mk_coma_expr (Coma.PElam ([], comaiser i { k = hloop ; b = hout ; c = hloop })) in
      let i2 = mk_coma_expr (Coma.PElam ([], mk_coma_expr (Coma.PEsym idout))) in
      let e = mk_coma_expr ((mk_coma_expr (iff -- Coma.PAv c) -- Coma.PAc i1)) -- (Coma.PAc i2) in
      let loop_body = mk_coma_expr ~loc (Coma.PEcut (phi, mk_coma_expr (Coma.PEbox (mk_coma_expr e)))) in
      let loop_def = def idloop w [] loop_body in
      let out_def = def idout w [] (mk_coma_expr (Coma.PEwox cont.k)) in
      mk_coma_expr (Coma.PEsym idloop)
      >>> [loop_def; out_def]
      |> mk_coma_expr
  | PSblock [] -> cont.k
  | PSblock (h::t) ->
      let ct = comaiser {pstmt_desc = PSblock t; pstmt_loc = h.pstmt_loc} cont in
      comaiser h { cont with k = ct }

let comaiser s =
  ! (comaiser s cont0)
  |> mk_coma_expr
  >>> [ifdef; faildef; haltdef]
  |> mk_coma_expr
