
type register = { register_name: string ;
                  register_size: int }

type label = string

type immediate =
    Ilab of label
  | Iint of int

type  operand = 
    Oimm of  immediate
  | Oreg of  register
  | Oabs of  label
  | Oind of  immediate * register * register * int

type instr = 
    Add of int * operand * operand
  | Sub of int * operand * operand
  | Lea of int * operand * operand
  | Inc of int * operand
  | Dec of int * operand
  | Not of int * operand
  | And of int * operand * operand
  | Or  of int * operand * operand
  | Xor of int * operand * operand
  | Neg of int * operand
  | Sal of int * operand * operand
  | Sar of int * operand * operand
  | Shr of int * operand * operand
  | Imul of int * operand * operand option * operand option
  | Idiv of int * operand
  | Div of int * operand
  | Cqto | Cltd
  | Cmp of int * operand * operand
  | Test of int * operand * operand
  | Call of label
  | Ret (* | Leave | Enter *)
  | Push of operand
  | Pop of operand
  | Movabs of int * operand * operand
  | Mov of int * operand * operand
  | Movs of int * int * operand * operand
  | Movz of int* int * operand * operand

type expr=
    Enone
  | Eint of int
  | Estr of string


type jump=
    E | NE | S | NS |
    G | GE | L | LE |
    A | AE | B | BE 

type dir=
    Ascii
  | Asciz
  | Long
  | String
  | Zero
  | Space
  | Bss
  | Globl 
  | Unknown of string

type dir_instruction = dir * expr list


type text_instr = 
    Tbranch of label
  | Tjump of jump * label
  | Tlabel of label
  | Tinstr of instr
  | Tdir of dir_instruction 
  | Tassert of string


type data_instr=
    Ddecl of label * dir_instruction list

type section =
    Stext of text_instr list
  | Sdata of data_instr list

type file = Coma_syntax.pdecl list * section list

(* 
module PP = struct
  open Format

  let register fmt r = 
    fprintf fmt "%%%s" r

  let immediate fmt i= 
    match i with 
      Iint(n) -> fprintf fmt "$%Ld" n
    | Istr s -> fprintf fmt "$%s" s


  let label fmt s = fprintf fmt "%s" s

  let operand fmt o =
    match o with
      Oimm i -> fprintf fmt "%a" immediate i
    | Oreg r -> fprintf fmt "%a" register r
    | Olab l -> fprintf fmt "%a" label l
    | Oind (i0, r0, r1, i1) -> fprintf fmt "%Ld(%a, %a, %Ld)" i0 register r0 register r1 i1


  let directive fmt d =
    match d with
      Ddir d -> fprintf fmt ".%s" d

  let expr fmt e =
    match e with
      Eint i -> fprintf fmt "%Ld" i
    | Enone -> ()
    | Estr s-> fprintf fmt "%s" s 

  let text_instr fmt i= 
    match i with 
      Tlabel l -> fprintf fmt "%a:" label l
    | Tinstr (s, ol) -> 
      let pp_sep fmt ()= fprintf fmt ", " in
      fprintf fmt "        %-7s %a" s (pp_print_list ~pp_sep operand ) ol 

    | TDirect (d,l) -> fprintf fmt "        %a %a" directive d label l
  let pp_sep_nl fmt () = fprintf fmt "@\n" 
  let data_instr fmt di=
    match di with
      Ddecl (l, del) -> 
      let ppv fmt (d, e) = fprintf fmt "        %a %a" directive d expr e in
      fprintf fmt "%a:@\n%a" label l (pp_print_list ~pp_sep:pp_sep_nl ppv) del


  let section fmt s=
    match s  with 
      Stext il -> fprintf fmt "        .text@\n%a" (pp_print_list ~pp_sep:pp_sep_nl text_instr) il
    | Sdata dl -> fprintf fmt "        .data@\n%a" (pp_print_list ~pp_sep:pp_sep_nl data_instr) dl

  let afile fmt sl= 
  let pp_sep fmt ()= fprintf fmt "@\n@\n" in 
  fprintf fmt "%a@\n" (pp_print_list ~pp_sep section) sl 

  let print_file file =
    printf "%a" afile file
end *)
