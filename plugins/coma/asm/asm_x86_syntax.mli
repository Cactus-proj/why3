type register = { register_name : string; register_size : int }
type label = string * Why3.Loc.position * Why3.Ptree.attr list
type immediate = Ilab of label | Iint of int

type operand =
  | Oimm of immediate
  | Oreg of register
  | Oabs of label
  | Oind of immediate * register * register * int

type instr =
  | Add of int * operand * operand
  | Sub of int * operand * operand
  | Lea of int * operand * operand
  | Inc of int * operand
  | Dec of int * operand
  | Not of int * operand
  | And of int * operand * operand
  | Andn of int * operand * operand * operand
  | Or of int * operand * operand
  | Xor of int * operand * operand
  | Neg of int * operand
  | Sal of int * operand * operand
  | Sar of int * operand * operand
  | Shr of int * operand * operand
  | Imul of int * operand * operand option * operand option
  | Idiv of int * operand
  | Div of int * operand
  | Cqto
  | Cltd
  | Cmp of int * operand * operand
  | Test of int * operand * operand
  | Call of label
  | Ret
  | Push of int * operand
  | Pop of int * operand
  | Movabs of int * operand * operand
  | Mov of int * operand * operand
  | Movs of int * int * operand * operand
  | Movz of int * int * operand * operand

type expr =
  | Eint of int
  | Estr of string
  | Elab of label

type condition = E | Ne | S | Ns | G | Ge | L | Le | A | Ae | B | Be

type directive =
  | Ascii
  | Asciz
  | Long
  | String
  | Zero
  | Space
  | Bss
  | Globl
  | Unknown of string

type dir_instruction = directive * expr list

type text_instr_desc =
  | Tjump of label
  | Tbranch of condition * label
  | Tlabel of label
  | Tinstr of instr
  | Tdir of dir_instruction
  | Tlogic of Asm_model.logic

type text_instr = {
  text_instr_desc : text_instr_desc;
  text_instr_loc : Why3.Loc.position;
}

type data_instr_desc = Ddecl of label * dir_instruction list

type data_instr = {
  data_instr_desc : data_instr_desc;
  data_instr_loc : Why3.Loc.position;
}

type section =
  | Stext of text_instr list
  | Sdata of data_instr list

type file = Coma_syntax.pdecl list * section list

module PP : sig
  open Format
  val text_instr : bool -> formatter -> text_instr -> unit
  val data_instr : formatter -> data_instr -> unit
  val section    : formatter -> section -> unit
  val afile      : formatter -> section list -> unit
  val print_file : section list -> unit
end

module Model : sig
  val get_loc : text_instr -> Why3.Loc.position

  val str2term :
    loc:Why3.Loc.position -> string -> Why3.Ptree.term

  val text_instr : text_instr -> Asm_model.model_codom
end

