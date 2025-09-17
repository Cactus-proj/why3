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

(** Types *)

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

open Mltree
open Coma_logic

let rec print_expr info fmt e =
  assert false (*TODO*)

let rec print_defn info fmt (hs, vsl, pl, e) =
  let print_var fmt vs =
    fprintf fmt "%a:%a" (print_lident info) vs.vs_name
      (print_ty info) vs.vs_ty in
  pp_print_list ~pp_sep:comma print_var

let print_decl info fmt d =
  match d with
  | Dtype _ -> fprintf fmt "Dtype@."
  | Dlet _  -> fprintf fmt "Dlet@."
  | Dval (_,_) -> fprintf fmt "Dval@."
  | Dexn (xs,_) -> fprintf fmt "Dexn %a@." (print_lident info) xs.xs_name
  | Dmodule (_,_) -> fprintf fmt "Dmodule@."

let print_decl =
  let memo = Hashtbl.create 16 in
  fun pargs ?old ?fname ~flat ({mod_theory = th} as m) fmt d ->
    ignore (old);
    let info = {
      info_syn          = pargs.Pdriver.syntax;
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
