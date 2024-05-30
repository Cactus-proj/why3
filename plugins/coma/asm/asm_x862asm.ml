open Asm_x86_syntax
open Asm_syntax

let transl (asm: section list) =
  let main = ref "" in
  let lab =
    let r = ref 0 in
    fun () ->
      incr r;
      Format.sprintf "assert'%db" !r,
      Format.sprintf "assert'%de" !r
    in
   let instr t = match t.text_instr_desc with
    | Tjump l        -> [Ajump l]
    | Tbranch (_, l) -> [Ainstr t; Abranch l]
    | Tlabel l       -> [Alabel  l]
    | Tinstr Ret     -> [Ahalt t.text_instr_loc]
    | Tinstr _       -> [Ainstr t]
    | Tdir (Globl, [Elab b]) ->
         main := fst b; []
    | Tassert  _
    | Tmassert _     ->
        let b, e = lab () in
        let lb = b, t.text_instr_loc in
        let le = e, t.text_instr_loc in
        [Alabel lb; Ainstr t; Alabel le]
    | _ -> [] in
  let section = function
    | Sdata _ -> None
    | Stext il -> Some (List.map instr il |> List.flatten)
  in
  let l = List.flatten (List.filter_map section asm) in
  if !main = "" then Why3.Loc.errorm "There is no entry point.";
  l, !main
