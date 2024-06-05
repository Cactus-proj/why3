open Asm_x86_syntax
open Why3

let labels = Hashtbl.create 16
type operand_type =
  | Mem
  | Reg of int
  | Imm

(* FAUX *)
let operand_size o=
  match o with
  | Oreg r -> r.register_size
  | Oind _ -> 64
  | Oimm i -> 64
  | Oabs l -> 64


let check_size s o=
match s with
| 0 -> true
| _ -> s = operand_size o

let check_dir_instr _d =
  ()

let check_instr ti =
  match ti.text_instr_desc with
  Tinstr i -> (
    match i with
    | And (size, o1, o2)
    | Or  (size, o1, o2)
    | Xor (size, o1, o2)
    | Sub (size, o1, o2)
    | Add (size, o1, o2)-> 
        if (check_size size o1) && (check_size size o2) then (
        match o1, o2 with        
        |Oreg _, Oreg _
        |Oreg _, Oind _
        |Oind _, Oreg _
        |Oimm _, Oreg _
        |Oimm _, Oind _ -> ()
        | _             -> 
          Loc.errorm ~loc:ti.text_instr_loc "Wrong type of operand."
        )
        else Loc.errorm ~loc:ti.text_instr_loc "Wrong size of operand."
    | Lea _
    | Inc _
    | Dec _
    | Not _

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
    | Movz _  -> ()
  )
  |_ -> assert false

let check_text_instr ti =
  match ti.text_instr_desc with
  | Tjump l
  | Tbranch (_, l)-> if not (Hashtbl.mem labels l)
                      then Hashtbl.add labels l false;
                      ()
  | Tlabel l      -> Hashtbl.add labels l true;
                      ()

  | Tinstr _      -> check_instr ti
  | Tdir d        -> check_dir_instr d
  | _ -> ()

let check_data_instr di =
  match di.data_instr_desc with
  | Ddecl (_, dil) -> List.iter check_dir_instr dil

let check_section s =
  match s with
  | Stext til -> List.iter check_text_instr til
  | Sdata dil -> List.iter check_data_instr dil


(* cette fonction a le type [unit] et échoue s'il y a un problème *)
let check _ast = ()
  (* List.for_all check_section ast
  && Hashtbl.fold (fun _ b cond -> b && cond) labels false  *)
