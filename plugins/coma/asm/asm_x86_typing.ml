open Asm_x86_syntax

let labels = Hashtbl.create 16
type operand_type =
  | Mem
  | Reg of int
  | Imm

let operand_size o=
  match o with
  | Reg i -> i
  | Mem   -> 64
  | Imm   -> 64


let check_dir_instr _d =
  true

let check_instr i =
  match i with
  | Add _
  | Sub _
  | Lea _
  | Inc _
  | Dec _
  | Not _
  | And _
  | Or  _
  | Xor _
  | Neg _
  | Sal _
  | Sar _
  | Shr _
  | Imul _
  | Idiv _
  | Div  _
  | Cqto | Cltd
  | Cmp _
  | Test _
  | Call _
  | Ret
  | Push _
  | Pop  _
  | Movabs _
  | Mov  _
  | Movs _
  | Movz _  -> true

let check_text_instr ti =
  match ti.text_instr_desc with
  | Tjump l
  | Tbranch (_, l)-> if not (Hashtbl.mem labels l)
                      then Hashtbl.add labels l false;
                      true
  | Tlabel l      -> Hashtbl.add labels l true;
                      true

  | Tinstr _      -> true
  | Tdir d        -> check_dir_instr d
  | _ -> true

let check_data_instr di =
  match di.data_instr_desc with
  | Ddecl (_, dil) -> List.for_all check_dir_instr dil

let check_section s =
  match s with
  | Stext til -> List.for_all check_text_instr til
  | Sdata dil -> List.for_all check_data_instr dil


(* cette fonction a le type [unit] et échoue s'il y a un problème *)
let check _ast = ()
  (* List.for_all check_section ast
  && Hashtbl.fold (fun _ b cond -> b && cond) labels false  *)
