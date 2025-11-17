(********************************************************************)
(*                                                                  *)
(*  The Why3 Verification Platform   /   The Why3 Development Team  *)
(*  Copyright 2010-2025 --  Inria - CNRS - Paris-Saclay University  *)
(*                                                                  *)
(*  This software is distributed under the terms of the GNU Lesser  *)
(*  General Public License version 2.1, with the special exception  *)
(*  on linking described in file LICENSE.                           *)
(********************************************************************)

open Format
open Why3
open Ident
open Pp
open Ity
open Term
open Ty
open Theory
open Pmodule
open Wstdlib
open Printer
open Pdriver
open Mltree
open Coma_logic

type info = {
  info_syn          : syntax_map;
  info_literal      : syntax_map;
  info_current_th   : Theory.theory;
  info_current_mo   : Pmodule.pmodule option;
  info_mo_known_map : Pdecl.known_map;
  info_fname        : string option;
  info_flat         : bool;
  info_prec         : int list Mid.t;
  info_current_ph   : string list; (* current path *)
}

(* extraction attributes *)
let optional_arg = create_attribute "ocaml:optional"
let named_arg = create_attribute "ocaml:named"
let ocaml_remove = create_attribute "ocaml:remove"

let is_optional ~attrs =
  Sattr.mem optional_arg attrs

let is_named ~attrs =
  Sattr.mem named_arg attrs

let is_ocaml_remove ~attrs =
  Ident.Sattr.mem ocaml_remove attrs

let ocaml_keywords =
  ["and"; "as"; "assert"; "asr"; "begin";
   "class"; "constraint"; "do"; "done"; "downto"; "else"; "end";
   "exception"; "external"; "false"; "for"; "fun"; "function";
   "functor"; "if"; "in"; "include"; "inherit"; "initializer";
   "land"; "lazy"; "let"; "lor"; "lsl"; "lsr"; "lxor"; "match";
   "method"; "mod"; "module"; "mutable"; "new"; "object"; "of";
   "open"; "or"; "private"; "rec"; "sig"; "struct"; "then"; "to";
   "true"; "try"; "type"; "val"; "virtual"; "when"; "while"; "with";
   "raise";]

let _is_ocaml_keyword =
  let h = Hstr.create 16 in
  List.iter (fun s -> Hstr.add h s ()) ocaml_keywords;
  Hstr.mem h

let char_to_alnumusquote c =
  match c with '\'' -> "\'" | _ -> char_to_alnumus c

(* iprinter: local names
   aprinter: type variables
   tprinter: toplevel definitions *)
let iprinter, aprinter, tprinter =
  let isanitize = sanitizer char_to_alnumus char_to_alnumusquote in
  let lsanitize = sanitizer char_to_lalnumus char_to_alnumusquote in
  create_ident_printer ocaml_keywords ~sanitizer:isanitize,
  create_ident_printer ocaml_keywords ~sanitizer:lsanitize,
  create_ident_printer ocaml_keywords ~sanitizer:lsanitize

let forget_id id = forget_id iprinter id
let _forget_ids = List.iter forget_id
let forget_var (id, _, _) = forget_id id
let forget_vars vl = List.iter forget_var vl

let print_global_ident ~sanitizer fmt id =
  let s = id_unique ~sanitizer tprinter id in
  Ident.forget_id tprinter id;
  pp_print_string fmt s

let print_path ~sanitizer fmt (q, id) =
  assert (List.length q >= 1);
  match Lists.chop_last q with
  | [], _ -> print_global_ident ~sanitizer fmt id
  | q, _  ->
      fprintf fmt "%a.%a"
        (print_list dot string) q (print_global_ident ~sanitizer) id

let rec remove_prefix acc current_path = match acc, current_path with
  | [], _ | _, [] -> acc
  | p1 :: _, p2 :: _ when p1 <> p2 -> acc
  | _ :: r1, _ :: r2 -> remove_prefix r1 r2

let is_local_id info id =
  Sid.mem id info.info_current_th.th_local ||
  Option.fold ~some:(fun m -> Sid.mem id m.Pmodule.mod_local)
    ~none:false info.info_current_mo

exception Local

let print_qident ~sanitizer info fmt id =
  try
    if info.info_flat then raise Not_found;
    if is_local_id info id then raise Local;
    let p, t, q =
      try Pmodule.restore_path id with Not_found -> Theory.restore_path id in
    let fname = if p = [] then info.info_fname else None in
    let m = Strings.capitalize (Ml_printer.module_name ?fname p t) in
    fprintf fmt "%s.%a" m (print_path ~sanitizer) (q, id)
  with
  | Not_found ->
      let s = id_unique ~sanitizer iprinter id in
      pp_print_string fmt s
  | Local ->
      let _, _, q =
        try Pmodule.restore_path id with Not_found ->
          Theory.restore_path id in
      let q = remove_prefix q (List.rev info.info_current_ph) in
      print_path ~sanitizer fmt (q, id)

let print_lident = print_qident ~sanitizer:Strings.uncapitalize
let print_uident = print_qident ~sanitizer:Strings.capitalize

let print_tv ~use_quote fmt tv =
  fprintf fmt (if use_quote then "'%s" else "%s")
    (id_unique aprinter tv.tv_name)

let protect_on ?(boxed=false) ?(be=false) b s =
  if b
  then if be
       then "begin@;<1 2>@["^^ s ^^ "@] end"
       else "@[<1>(" ^^ s ^^ ")@]"
  else if not boxed then "@[<hv>" ^^ s ^^ "@]"
  else s

let star fmt () = fprintf fmt " *@ "

let rec print_list2 sep sep_m print1 print2 fmt (l1, l2) =
  match l1, l2 with
  | [x1], [x2] ->
      print1 fmt x1; sep_m fmt (); print2 fmt x2
  | x1 :: r1, x2 :: r2 ->
      print1 fmt x1; sep_m fmt (); print2 fmt x2; sep fmt ();
      print_list2 sep sep_m print1 print2 fmt (r1, r2)
  | _ -> ()

let complex_syntax s =
  String.contains s '%' || String.contains s ' ' || String.contains s '('

module OCOMAL = struct
  type param2 =
    | Pv of vsymbol
    | Pr of vsymbol
    | Pc of hsymbol * (param2 * bool) list
    | Pu

  type expr2 =
    | Esym of hsymbol
    | Elam of (param2 * bool) list * expr2
    | Eapp of expr2 * argument2 list
    | Edef of expr2 * bool * defn2 list
    | Eset of expr2 * (vsymbol * term) list
    | Elet of expr2 * (vsymbol * term * bool) list
    | Eany

  and argument2 =
    | Av of term
    | Ar of vsymbol
    | Ac of expr2
    | Au

  and defn2 = hsymbol * (param2 * bool) list * expr2

  let h_ghost = Hashtbl.create 10

  module PP (M: sig val pp_term : formatter -> term -> unit end) = struct
    let rec param2 i fmt (p,g) = match p with
      | Pv v when g -> fprintf fmt "r@%i}%s" i v.vs_name.id_string
      | Pv v -> fprintf fmt "%s" v.vs_name.id_string
      | Pr v when g -> fprintf fmt "@%s" v.vs_name.id_string
      | Pr v -> fprintf fmt "%s" v.vs_name.id_string
      | Pc (h,pl) ->
          let i = ref ~-1 in
          let ppv fmt = fprintf fmt "%s%a" (if g then "@" else "") (incr i; param2 !i) in
          fprintf fmt "(%s : %a)" h.hs_name.id_string
            (pp_print_list ~pp_sep:space ppv) pl
      | Pu -> fprintf fmt "()"

    let rec expr2 fmt = function
      | Esym h -> fprintf fmt "%s" h.hs_name.id_string
      | Eapp (e,al) ->
          fprintf fmt "%a @@ (@[%a@])"
            expr2 e
            (pp_print_list ~pp_sep:(fun fmt () -> fprintf fmt ",@\n") argument2) al
      | Edef (e, nrec, dl) ->
          fprintf fmt "%a@\n%a"
            (pp_print_list ~pp_sep:newline defn2) dl
            expr2 e
      | Elam ([], e) ->
          fprintf fmt "(-> @[%a@])" expr2 e
      | Elam (pl, e) ->
          let i = ref 0 in
          fprintf fmt "(fun %a ->@ @[<hov 2>%a@])"
            (pp_print_list ~pp_sep:space (fun fmt p -> param2 !i fmt p; incr i)) pl
            expr2 e
      | Eany -> fprintf fmt "any"
      | Eset (e, _) -> fprintf fmt "{set}@\n%a" expr2 e
      | Elet (e, _) -> fprintf fmt "{let}@\n%a" expr2 e

    and argument2 fmt = function
      | Av t -> fprintf fmt "%a" M.pp_term t
      | Ar v -> fprintf fmt "%s" v.vs_name.id_string
      | Ac e -> fprintf fmt "(@[%a@])" expr2 e
      | Au   -> fprintf fmt "()"

  and defn2 fmt (h, pl, e) =
    let i = ref 0 in
    fprintf fmt "@[<hov 2>let %s @[%a@] =@ @[%a@]@]"
        h.hs_name.id_string
        (pp_print_list ~pp_sep:space (fun fmt p -> param2 !i fmt p; incr i)) pl
        expr2 e
  end

  let rec transl_arg (e: expr) (acc: argument2 list) = match e with
    | Eapp (e, Av a) -> transl_arg e ((Av a)::acc)
    | Eapp (e, Ar a) -> transl_arg e ((Ar a)::acc)
    | Eapp (e, Ac a) -> transl_arg e ((Ac (transl a))::acc)
    | _ -> Eapp (transl e, acc)

  and transl_param (p: param): param2 * bool = match p with
    | Pv v -> Pv v, is_ocaml_remove ~attrs:v.vs_name.id_attrs
    | Pr r -> Pr r, is_ocaml_remove ~attrs:r.vs_name.id_attrs
    | Pc (h,[],p) -> Pc (h, List.map transl_param p), false
    | _ -> assert false

  (* almost morphism : uncurry applications and remove 0-ary functions *)
  and transl (e: expr): expr2 = begin match e with
    | Eapp _         -> transl_arg e []
    | Esym h         -> Esym h
    | Elam ([], e)   -> transl e
    | Elam (pi, e)   -> Elam (List.map transl_param pi, transl e)
    | Edef (e, r, l) -> Edef (transl e, r, List.map transl_defn l)
    | Eset (e, l)    -> Eset (transl e, l)
    | Elet (e, l)    -> Elet (transl e, l)
    | Ecut (_, _, e)
    | Ebox e
    | Ewox e -> transl e
    | Eany -> Eany
    end

  and transl_defn ((h,vl,pl,e): defn): defn2 =
    let pl = List.map transl_param pl in
    List.iteri (fun i (_,b) -> if b then Hashtbl.add h_ghost (h.hs_name,i) ()) pl;
    h, pl, transl e


  (* `sanitize` operation adds `fun () ->`
     where it is required to freeze the computation of the continuations *)

  let rec sanitize_args ~arg =
    List.map (function
      | Ar _ | Av _ | Au as a -> a
      | Ac e -> Ac (sanitize ~arg e))

  (* identity *)
  and sanitize ?(arg=false) (e: expr2) : expr2 = begin match e with

    | Eapp _ when arg ->
        Elam ([], sanitize ~arg:false e)

    | Eapp (Esym h, a) when h.hs_name.id_string = "if" ->
        assert (List.length a = 3);
        let a = sanitize_args ~arg:false a in
        Eapp (Esym h, a)

    | Eapp (Esym h, a) ->
        assert (a <> [] && arg = false);
        let a = sanitize_args ~arg:true a in
        Eapp (Esym h, a)

    | Eapp (e, a) ->
        assert (a <> [] && arg = false);
        let a = sanitize_args ~arg:true a in
        let e = sanitize ~arg e in
        Eapp (e, a)

    | Esym h when arg -> Esym h
    | Esym h          ->  Eapp (Esym h, [Au])

    (* morphism *)
    | Elam (pi, e)   ->
        assert (pi <> []);
        Elam (pi, sanitize ~arg:false e)
    | Edef (e, r, l) -> Edef (sanitize ~arg e, r, List.map sanitize_defn l)
    | Eset (e, l)    -> Eset (sanitize ~arg e, l)
    | Elet (e, l)    -> Elet (sanitize ~arg e, l)
    | Eany -> Eany
    end

  and sanitize_defn ((h,pl,e): defn2): defn2 =
    h, pl, sanitize e


  (* Second sanitizer : removes ghosts parameters and corresponding arguments *)

  module Mmap = Map.Make(struct
      type t = ident * int
      let compare (id1,n1) (id2,n2) =
        let idc = id_compare id1 id2 in
        if idc = 0 then Int.compare n1 n2
        else idc
    end)

  let m_init () =
    Hashtbl.fold (fun k () acc -> Mmap.add k () acc) h_ghost Mmap.empty

  let rec sanitize2_arg m = function
    | Au | Ar _ | Av _ as a -> a
    | Ac e -> Ac (sanitize2 m e)

  and sanitize2_param (p,g) = begin match p with
    | Pu | Pv _ | Pr _ -> p
    | Pc (h,p) -> Pc (h, List.map sanitize2_param p)
    end, g

  and sanitize2 m = function
    | Eapp (Esym h, args) ->
        let l = Lists.filter_mapi
          (fun i a ->
            if not (Mmap.mem (h.hs_name,i) m)
            then Some (sanitize2_arg m a)
            else None)
          args in
        Eapp (Esym h, l)
    | Eapp (e, args) -> Eapp (sanitize2 m e, List.map (sanitize2_arg m) args)
    | Elam (pi, e)   -> Elam (pi, sanitize2 m e)
    | Edef (e, r, l) ->
        let mm = List.fold_left (fun acc (h,pl,_) ->
          let _, m2 = List.fold_left
            (fun (i,m) (p,b) ->
              if b then i+1, Mmap.add (h.hs_name,i) () m
              else i+1, m) (0,m) pl in
          m2) m l in
        Edef (sanitize2 mm e, r, List.map (sanitize2_defn ~m:mm) l)
    | Eset (e, l)    -> Eset (sanitize2 m e, l)
    | Elet (e, l)    -> Elet (sanitize2 m e, l)
    | Esym h -> Esym h
    | Eany -> Eany

  and sanitize2_defn ?(m=m_init ()) ((h,pl,e): defn2): defn2 =
    let _, pl, m2 = List.fold_left
      (fun (i,pl,m) (p,b) ->
        if b then i+1, pl, Mmap.add (h.hs_name,i) () m
        else i+1, (p,b)::pl, m) (0,[],m) pl in
    (h, List.rev pl, sanitize2 m2 e)

end

(** Types *)

let rec print_ty' ?(use_quote=true) ?(paren=false) info fmt ty =
  match ty with
  | Tvar tv ->
      print_tv ~use_quote fmt tv
  | Ttuple [] ->
      pp_print_string fmt "unit"
  | Ttuple [t] ->
      print_ty'  ~use_quote ~paren info fmt t
  | Ttuple tl ->
      fprintf fmt (protect_on paren "@[%a@]")
        (print_list star (print_ty' ~use_quote ~paren:true info)) tl
  | Tarrow (t1, t2) ->
      fprintf fmt (protect_on paren "%a -> %a")
        (print_ty' ~use_quote ~paren info) t1
        (print_ty'
        ~use_quote ~paren info) t2
  | Tapp (ts, tl) ->
      match query_syntax info.info_syn ts with
      | Some s when complex_syntax s ->
          fprintf fmt (protect_on paren "%a")
            (syntax_arguments s (print_ty' ~use_quote ~paren:true info)) tl
      | Some s ->
         fprintf fmt (protect_on paren "%a%s")
           (print_list_suf space (print_ty' ~use_quote ~paren:true info)) tl
           s
      | None   ->
          match tl with
          | [] ->
              (print_lident info) fmt ts
          | [ty] ->
              fprintf fmt (protect_on paren "%a@ %a")
                (print_ty' ~use_quote ~paren:true info) ty (print_lident info)
                ts
          | tl ->
              fprintf fmt (protect_on paren "(%a)@ %a")
                (print_list comma (print_ty' ~use_quote ~paren:false info)) tl
                (print_lident info) ts


let rec print_ty ?(use_quote=true) ?(paren=false) info fmt ty =
  match ty.ty_node with
  | Tyvar tv ->
      print_tv ~use_quote fmt tv
  | Tyapp (ts, tl) ->
      match query_syntax info.info_syn ts.ts_name with
      | Some s when complex_syntax s ->
          fprintf fmt (protect_on paren "%a")
            (syntax_arguments s (print_ty ~use_quote ~paren:true info)) tl
      | Some s ->
         fprintf fmt (protect_on paren "%a%s")
           (print_list_suf space (print_ty ~use_quote ~paren:true info)) tl
           s
      | None   ->
          match tl with
          | [] ->
              (print_lident info) fmt ts.ts_name
          | [ty] ->
              fprintf fmt (protect_on paren "%a@ %a")
                (print_ty ~use_quote ~paren:true info) ty (print_lident info)
                ts.ts_name
          | tl ->
              fprintf fmt (protect_on paren "(%a)@ %a")
                (print_list comma (print_ty ~use_quote ~paren:false info)) tl
                (print_lident info) ts.ts_name

let print_binop fmt (o: Term.binop) =
  match o with
  | Tand -> fprintf fmt "&&"
  | Tor ->  fprintf fmt "||"
  | Timplies -> assert false
  | Tiff ->
      assert false
      (* fprintf fmt "&& false && (*erasable*)" *)

let is_tvar t =
  match t.t_node with
  | Tvar _ -> true
  | _ -> false

let is_ttrue info t =
  match t.t_node with
  | Ttrue -> true
  | Tapp (l, []) ->
      begin match query_syntax info.info_syn l.ls_name with
      | Some "true" -> true
      | _   -> false
      end
  | _ -> false

let is_tfalse info t =
  match t.t_node with
  | Ttrue -> true
  | Tapp (l, []) ->
      begin match query_syntax info.info_syn l.ls_name with
      | Some "false" -> true
      | _   -> false
      end
  | _ -> false

let non_par_req t =
  match t.t_node with
  | Tvar _
  | Tconst _
  | Tapp (_, []) -> true
  | _ -> false

let hvs = Hvs.create 12
let register_vs v = Hvs.add hvs v ()
let register_pl pl =
  List.iter (function (OCOMAL.Pr v,_) -> register_vs v | _ -> ()) pl

let is_ref v = Hvs.mem hvs v

let rec print_term info fmt (tt: term) =
  match tt.t_node with
  | Tvar v when is_ref v ->
      fprintf fmt "!%a" (print_lident info) v.vs_name
  | Tvar v ->
      print_lident info fmt v.vs_name
  | Tconst c ->
      Constant.print_def fmt c
  | Tapp (l, []) ->
      begin match query_syntax info.info_syn l.ls_name with
      | Some s -> fprintf fmt "%s" s
      | None   -> print_lident info fmt l.ls_name
      end
  | Tapp (f, args) ->
      let protected_term fmt a =
        fprintf fmt
          (if non_par_req a then "%a" else "(%a)")
          (print_term info) a in
      begin match query_syntax info.info_syn f.ls_name with
      | Some s when complex_syntax s ->
          fprintf fmt "%a"
            (syntax_arguments s (print_term info)) args
      | Some s ->
          fprintf fmt "%s@ @[<hov 2>%a@]" s
            (pp_print_list ~pp_sep:space protected_term) args
      | None ->
          fprintf fmt "%a@ @[<hov 2>%a@]"
            (print_lident info) f.ls_name (pp_print_list ~pp_sep:space protected_term) args
      end
  | Tif (t1, t2, t3) ->
      if is_ttrue info t2 then
        if is_tfalse info t3 then
          fprintf fmt "%a" (print_term info) t1
        else
          fprintf fmt "%a || %a"
            (print_term info) t1
            (print_term info) t2
      else
        fprintf fmt "(if %a then %a else %a)"
          (print_term info) t1
          (print_term info) t2
          (print_term info) t3
  | Tlet (t1, t2) -> (*TODO*) ()
      (* print_term info fmt (t_let t1 t2) *)
  | Tcase (_, _) -> (*TODO*) ()
  | Teps t -> (*TODO*)
      (* let () = assert false in *)
      let _, t = t_open_bound t in
      (* eprintf "--%a@." (print_term info) t; *)
      print_term info fmt t
  | Tquant (q, t) -> (*TODO*)
      let _,_, t = t_open_quant t in
      (* eprintf "--%a@." (print_term info) t; *)
      print_term info fmt t
  | Tbinop (Tiff, t1, t2) ->
      fprintf fmt "if (%a) || (%a) then (%a) && (%a) else true"
        (print_term info) t1
        (print_term info) t2
        (print_term info) t1
        (print_term info) t2
  | Tbinop (o, t1, t2) ->
      fprintf fmt "(%a) %a (%a)"
        (print_term info) t1
         print_binop o
        (print_term info) t2
  | Tnot t -> fprintf fmt "not (%a)" (print_term info) t
  | Ttrue -> fprintf fmt "true"
  | Tfalse -> fprintf fmt "false"

and print_letin info fmt (vs, t, mut) =
  if mut then
    fprintf fmt "let %a : (%a) ref = ref (%a) in"
      (print_lident info) vs.vs_name
      (print_ty info) vs.vs_ty
      (print_term info) t
  else
    fprintf fmt "let %a : %a = %a in"
      (print_lident info) vs.vs_name
      (print_ty info) vs.vs_ty
      (print_term info) t

let rec print_param ?(names=true) info fmt (p, ghost:OCOMAL.param2 * bool) =
  if not ghost then match p with
  | Pv vs when names ->
      fprintf fmt "(%a: %a)"
        (print_lident info) vs.vs_name
        (print_ty info) vs.vs_ty
  | Pv vs  ->
      fprintf fmt "(%a)"
        (print_ty info) vs.vs_ty
  | Pr vs when names ->
      fprintf fmt "(%a: %a ref)"
        (print_lident info) vs.vs_name
        (print_ty info) vs.vs_ty
  | Pr vs ->
      fprintf fmt "(%a ref)"
        (print_ty info) vs.vs_ty
  | Pc (hs, []) when names ->
      fprintf fmt "(%a: unit -> 'a)"
        (print_lident info) hs.hs_name
  | Pc (hs, []) ->
      fprintf fmt "(unit -> 'a)"
  | Pc (hs, pl) when names ->
      fprintf fmt "(%a: %a -> 'a)"
        (print_lident info) hs.hs_name
        (print_params ~names:false info) pl
  | Pc (hs, pl) ->
      fprintf fmt "(%a -> 'a)"
        (print_params ~names:false info) pl
  | Pu -> fprintf fmt "unit"

and print_params ?(names=true) info fmt pl =
  let pp_sep fmt () = if names then fprintf fmt "@ " else fprintf fmt "->@ " in
  pp_print_list ~pp_sep (print_param ~names info) fmt pl

let print_basic_hsym fmt info h =
  match query_syntax info.info_syn h.hs_name, h.hs_name.id_string with
  | Some s, ("halt" | "fail") ->
      fprintf fmt "(fun () -> %s)" s
  | Some s, _ ->
      fprintf fmt "%s" s
  | None, _ ->
      fprintf fmt "%a"
        (print_lident info) h.hs_name

let rec print_expr info fmt: OCOMAL.expr2 -> unit = function
  | Eany   -> fprintf fmt "assert false (* unreachable *)"
  | Esym h -> print_basic_hsym fmt info h
  | Elet (e, l) ->
      List.iter (function (v,_,true) -> register_vs v | _ -> ()) l;
      fprintf fmt "%a@\n@[%a@]"
        (pp_print_list ~pp_sep:newline (print_letin info)) l
        (print_expr info) e
  | Eapp (Esym h, args) ->
      begin match query_syntax info.info_syn h.hs_name with
      | Some s when "if %1 then %2 else %3" = s ->
          begin match args with
          | [c;t;e] ->
              fprintf fmt
                "@[<hv>@[<hv>if %a@]\
                 @;<1 0>@[<hv 2>then@;%a@]\
                 @;<1 0>@[<hv 2>else@;%a@]@]"
                (print_arg info) c
                (print_arg info) t
                (print_arg info) e
          | _ -> assert false end
      | Some s when complex_syntax s ->
          fprintf fmt "%a"
            (syntax_arguments s (print_arg info)) args
      | Some s ->
          fprintf fmt "@[%s @[%a@]@]" s
            (pp_print_list ~pp_sep:space (print_arg info)) args
      | None   ->
          fprintf fmt "@[%a @[%a@]@]"
            (print_lident info) h.hs_name
            (pp_print_list ~pp_sep:space (print_arg info)) args
      end
  | Eapp ((Elam _) as e, args) ->
      fprintf fmt "@[%a@ @[%a@]@]"
        (print_expr info) e
        (pp_print_list ~pp_sep:space (print_arg info)) args
  | Eapp (e, args) ->
      fprintf fmt "@[(%a)@ @[%a@]@]"
        (print_expr info) e
        (pp_print_list ~pp_sep:space (print_arg info)) args
  | Edef (e, b, l) ->
      fprintf fmt "%a@\n%a"
      (pp_print_list ~pp_sep:newline (print_defn ~local:true ~is_rec:(not b) info)) l
      (print_expr info) e
  | Elam ([], e) ->
      fprintf fmt "(fun () ->@ @[<hov 2>%a@])" (print_expr info) e
  | Elam (p, e) ->
      fprintf fmt "(fun @[%a@] ->@ @[<hov 2>%a@])"
        (print_params info) p
        (print_expr info) e
  | Eset (e, l) ->
      let ppv fmt (vs, t) =
        fprintf fmt "%a := %a;"
          (print_lident info) vs.vs_name
          (print_term info) t in
      fprintf fmt "%a@\n%a"
        (pp_print_list ~pp_sep:newline ppv) l
        (print_expr info) e

and print_arg info fmt = function
  | Av v ->
      fprintf fmt
        (if non_par_req v then "%a" else "(%a)")
        (print_term info) v
  | Ar r        -> fprintf fmt "%a"   (print_lident info) r.vs_name
  | Ac (Esym h) -> print_basic_hsym fmt info h
  | Ac e        -> fprintf fmt "(%a)" (print_expr info) e
  | Au          -> fprintf fmt "()"

and print_defn ?(local=false) ?(is_rec=true) info fmt (hs, pl, e) =
  register_pl pl;
  fprintf fmt "@[<hov 2>let%s %a @[%a@]%s %s=@ @[%a@]%s@ @]"
    (if is_rec then " rec" else "")
    (print_lident info) hs.hs_name
    (print_params info) pl
    (if pl = [] then "()" else "")
    (if local then "" else ": 'a ")
    (print_expr info) e
    (if local then " in" else "");
  List.iter OCOMAL.(function
    | Pr v,_ | Pv v,_ -> forget_id v.vs_name
    | _ -> ()) pl

let print_tv_args ~use_quote fmt = function
  | []   -> ()
  | [tv] -> fprintf fmt "%a@ " (print_tv ~use_quote) tv
  | tvl  ->
      fprintf fmt "(%a)@ " (print_list comma (print_tv ~use_quote)) tvl

let print_type_decl info fst fmt (its: its_defn) =
  let print_constr fmt (id, cs_args) =
    match cs_args with
    | [] -> fprintf fmt "@[<hov 4>| %a@]" (print_uident info) id
    | l -> fprintf fmt "@[<hov 4>| %a of %a@]" (print_uident info) id
             (print_list star (print_ty' ~use_quote:true ~paren:true info)) l in
  let print_field fmt (is_mutable, id, ty) =
    fprintf fmt "%s%a: @[%a@];" (if is_mutable then "mutable " else "")
      (print_lident info) id (print_ty' ~use_quote:true ~paren:false info) ty in
  let print_def fmt = function
    | None -> ()
      (* begin match query_syntax info.info_syn its.its_name with
      | Some s -> fprintf fmt " =@ %s" s
      | None -> ()
      end *)
    | Some (Ddata csl) ->
        fprintf fmt " =@\n%a" (print_list newline print_constr) csl
    | Some (Drecord fl) ->
        fprintf fmt " = %s{@\n%a@\n}"
          (if its.its_private then "private " else "")
          (print_list newline print_field) fl
    | Some (Dalias ty) ->
        fprintf fmt " =@ %a" (print_ty' ~use_quote:true ~paren:false info) ty
    | Some (Drange _) ->
        fprintf fmt " =@ Z.t"
    | Some (Dfloat _) ->
        assert false (*TODO*)
  in
  let attrs = its.its_name.id_attrs in
  if not (is_ocaml_remove ~attrs) then
    fprintf fmt "@[<hov 2>@[%s %a%a@]%a@]"
      (if fst then "type" else "and")
      (print_tv_args ~use_quote:true) its.its_args
      (print_lident info) its.its_name
      print_def its.its_def

let print_decl info fmt d =
  match d with
  | Dtype dl ->
      fprintf fmt "%a@." (print_list_next newline (print_type_decl info)) dl
  | Dlet _  -> fprintf fmt "Dlet@."
  | Dval (_,_) -> fprintf fmt "Dval@."
  | Dexn (xs,_) ->
      let defn = Wid.find Coma_typing.hs_db xs.xs_name in
      let defn = OCOMAL.transl_defn defn in
      let defn = OCOMAL.sanitize_defn defn in
      let defn = OCOMAL.sanitize2_defn defn in
      let module M = OCOMAL.PP(struct let pp_term = print_term info end) in
      printf "%a@\n@." M.defn2 defn;
      fprintf fmt "%a@\n@\n" (print_defn info) defn
  | Dmodule (_,_) -> fprintf fmt "Dmodule@."

let print_decl =
  let memo = Hashtbl.create 16 in
  fun pargs ?old ?fname ~flat ({mod_theory = th} as m) fmt d ->
    ignore (old);
    let info_syn =
      Mid.fold (fun k v acc ->
        let kk = try
          let hs,_,_,_ = Wid.find Coma_typing.hs_db k in
          hs.hs_name
          with Not_found -> k in
        Mid.add kk v acc)
      pargs.Pdriver.syntax Mid.empty in
    let info = {
      info_syn          = info_syn;
      info_literal      = pargs.Pdriver.literal;
      info_current_th   = th;
      info_current_mo   = Some m;
      info_mo_known_map = m.mod_known;
      info_fname        = Option.map Ml_printer.clean_name fname;
      info_flat         = flat;
      info_prec         = pargs.Pdriver.prec;
      info_current_ph   = [];
      } in
    if not (Hashtbl.mem memo d) then begin Hashtbl.add memo d ();
      print_decl info fmt d end

let ng suffix ?fname m =
  let mod_name = m.mod_theory.th_name.id_string in
  let path     = m.mod_theory.th_path in
  (Ml_printer.module_name ?fname path mod_name) ^ suffix

let ocaml_printer = Pdriver.{
    desc = "printer for Coma";
    implem_printer = {
        filename_generator = ng ".ml";
        decl_printer = print_decl ~flat:false;
        prelude_printer = default_prelude_printer;
        header_printer = dummy_border_printer;
        footer_printer = dummy_border_printer;
      };
    flat_printer = {
        filename_generator = ng ".ml";
        decl_printer = print_decl ~flat:true;
        prelude_printer = default_prelude_printer;
        header_printer = dummy_border_printer;
        footer_printer = dummy_border_printer;
      };
    interf_printer = None
  }

let () = Pdriver.register_printer "coma" ocaml_printer
