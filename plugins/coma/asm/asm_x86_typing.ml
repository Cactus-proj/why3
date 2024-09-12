open Asm_x86_syntax
open Why3
open Asm_model

let labels = Hashtbl.create 16

let iimm_range n =
  n < 0x800000000000 && n >= -2147483648

(* FAUX *)
let rec operand_size o loc=
  match o with
  | Oreg r -> r.register_size
  | Oind _ -> check_oind o loc; 0 (* FIXED?*)
  | Oimm Iint n ->
      if not (iimm_range n)
      then Loc.errorm ~loc  "Immediate value must be representable on 4 signed bytes."
      else 0
      (* 0 car compatible avec tout*)
  | Oimm Ilab _ -> 0 (* FIX ME *)
  | Oabs _      -> 64

and check_size s o loc=
  match s, operand_size o loc with
  | _, 0
  | 0, _ -> ()
  | n1, n2 -> if n1 <> n2
              then Loc.errorm ~loc "Wrong size of operand."


and check_oind o loc =
  match o with
  | Oind (Iint i, r1, r2, s) ->
      if not (iimm_range i)
      then Loc.errorm ~loc  "Immediate value must be representable on 4 signed bytes."
      else begin
        check_size 64 (Oreg r1) loc;
        check_size 64 (Oreg r2) loc;
        if s <> 1 && s <> 2 && s <> 4 && s <> 8
        then Loc.errorm ~loc  "Scale value must be 1, 2, 4 or 8."
      end
  | Oind (Ilab _l, _r1, _r2, _s) -> assert false
  | _ -> assert false

let check_dir_instr _d = () (* TODO *)

let verify_sd s1 s2 o1 o2 loc=
  check_size s1 o1 loc;
  check_size s2 o2 loc;
  match o1, o2 with
  | Oreg _, Oreg _
  | Oimm _, Oreg _
  | Oreg _, Oind _
  | Oind _, Oreg _
  | Oimm _, Oind _ -> ()
  | _              -> Loc.errorm ~loc "Wrong type of operand."

let verify_d s o loc =
  check_size s o loc;
  match o with
  | Oreg _
  | Oind _ -> ()
  | _ -> Loc.errorm ~loc "Wrong type of operand."

let verify_lea s o1 o2 loc=
  check_size s o1 loc;
  check_size s o2 loc;
  match o1, o2 with
  | Oind _, Oreg _ -> ()
  | _ -> Loc.errorm ~loc "Wrong type of operand."

let verify_shifts s o1 o2 loc =
  check_size s o1 loc;
  check_size s o2 loc;
  match o1, o2 with
  (*| Oimm _ , Oreg _ TODO *)
  | Oimm _ , Oreg _ -> ()
  | _ -> Loc.errorm ~loc "Wrong type of operand."

let check_instr i loc =
  match i with
  | Cmp  (size, o1, o2)
  | Test (size, o1, o2)
  | Mov  (size, o1, o2)
  | And  (size, o1, o2)
  | Or   (size, o1, o2)
  | Xor  (size, o1, o2)
  | Sub  (size, o1, o2)
  | Add  (size, o1, o2)   -> verify_sd size size o1 o2 loc
  | Movs (s1, s2, o1, o2)
  | Movz (s1, s2, o1, o2) -> verify_sd s1 s2 o1 o2 loc
  | Inc  (s, o)
  | Idiv (s, o)
  | Div  (s, o)
  | Pop  (s, o)
  | Dec  (s, o)
  | Not  (s, o)
  | Neg  (s, o)
  | Imul (s, o, None, None) -> verify_d s o loc
  | Lea (s, o1, o2)         -> verify_lea s o1 o2 loc;
  | Sal (s, o1, o2)
  | Sar (s, o1, o2)
  | Shr (s, o1, o2)         -> verify_shifts s o1 o2 loc;
  | Push (s, o) ->
      let os = operand_size o loc in
      if not (os = s && (s = 8 || s = 16 || s=64))
      then Loc.errorm ~loc "Wrong operand size."
  | Andn _ -> () (* todo *)
  | Imul _
  | Movabs _
  | Call _
  | Ret | Cqto | Cltd -> ()

let _check_text_instr t =
  match t.text_instr_desc with
  | Tjump l
  | Tbranch (_, l) ->
      if not (Hashtbl.mem labels l) then Hashtbl.add labels l false
  | Tlabel l -> Hashtbl.add labels l true
  | Tinstr i -> check_instr i t.text_instr_loc
  | Tdir   d -> check_dir_instr d
  | _ -> ()

let gen_sym =
  let r = ref 0 in
  fun () -> incr r; "invariant'" ^ (string_of_int !r)

 let trans l =
   let lab = {
     text_instr_desc = Tlabel (gen_sym (), Loc.dummy_position);
     text_instr_loc  = Loc.dummy_position
   } in
   let rec aux l acc =
     match l, acc with
     | [],    _  -> List.rev acc
     | e::ll, [] -> aux ll (e::[lab])
     | { text_instr_desc=Tlogic Linvariant s; text_instr_loc=loc }::ll, _ ->
        aux ll ({text_instr_desc = Tlogic (Lassert s); text_instr_loc=loc}::acc)
     | _ -> assert false
   in
   aux l []

let is_invariant = function
  | { text_instr_desc = Tlogic (Linvariant _); _} -> true
  | _ -> false

let rec fold_filter_map l acc acc2 = match l with
  | h :: t when is_invariant h -> fold_filter_map t (h::acc) acc2
  | e :: t                     -> fold_filter_map t [] ((e::trans acc)::acc2)
  | []                         -> assert (acc = []); List.rev (List.flatten acc2)

let check_data_instr d =
  match d.data_instr_desc with
  | Ddecl (_, l) -> List.iter check_dir_instr l

let check_section s = match s with
  | Stext t -> Stext (fold_filter_map t [] [])
  | Sdata d -> List.iter check_data_instr d; s

let check ast =
  let ast = List.map check_section ast in
  Hashtbl.iter (fun a b ->
      let loc = snd a in
      if not b then Loc.errorm ~loc "Undefined reference.") labels;
  ast
