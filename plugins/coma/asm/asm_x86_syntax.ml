open Why3

type register = { register_name: string;
                  register_size: int }

type label = string (* * Loc.position *)

type immediate =
  | Ilab of label
  | Iint of int

type  operand =
  | Oimm of  immediate
  | Oreg of  register
  | Oabs of  label
  | Oind of  immediate * register * register * int

type instr =
  | Add of int * operand * operand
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
  | Ret
  | Push of int * operand
  | Pop of int * operand
  | Movabs of int * operand * operand
  | Mov of int * operand * operand
  | Movs of int * int * operand * operand
  | Movz of int* int * operand * operand

type expr=
  | Eint of int
  | Estr of string
  | Elab of label


type jump=
  | E | Ne | S | Ns 
  | G | Ge | L | Le 
  | A | Ae | B | Be


type dir=
  | Ascii
  | Asciz
  | Long
  | String
  | Zero
  | Space
  | Bss
  | Globl
  | Unknown of string

type dir_instruction = dir * expr list

(*
type text_instr = {text_instr_desc: text_instr_desc;
                   text_instr_loc: Loc.position}   
*)

type text_instr(*_desc*) =
  | Tbranch of label
  | Tjump of jump * label
  | Tlabel of label
  | Tinstr of instr
  | Tdir of dir_instruction
  | Tassert of string
  | Tmassert of string

(*
type data_instr = {data_instr_desc: text_instr_desc;
                   data_instr_loc: Loc.position}   
*)

type data_instr(* _desc *)=
  | Ddecl of label * dir_instruction list

type section =
  | Stext of text_instr list
  | Sdata of data_instr list

type file = Coma_syntax.pdecl list * section list
module PP= struct
  open Format

  let string_buffer  = Buffer.create 1024


  let preproc_str s=
    Buffer.add_char string_buffer '\"';
    String.iter (fun c ->
      match c with
      | '\n' -> Buffer.add_string string_buffer "\\n"
      | '\t' -> Buffer.add_string string_buffer "\\t"
      | '\\' -> Buffer.add_string string_buffer "\\\\"
      | _ -> Buffer.add_char string_buffer c
    ) s;
    Buffer.add_char string_buffer '\"';
    let tmp =Buffer.contents string_buffer in
    Buffer.reset string_buffer;
    tmp

  let int_to_size fmt i=
    match i with
      0  -> ()
    | 8  -> fprintf fmt "%s" "b"
    | 16 -> fprintf fmt "%s" "w"
    | 32 -> fprintf fmt "%s" "l"
    | 64 -> fprintf fmt "%s" "q"
    | _  -> assert false

  let register fmt r=
    fprintf fmt "%%%s" r.register_name

  let label fmt l=
    fprintf fmt "%s" l

  let immediate fmt i=
  match i with
    Iint n -> fprintf fmt "%d" n
  | Ilab l -> fprintf fmt "%s" l

  let operand fmt = function
    | Oimm i -> fprintf fmt "$%a" immediate i
    | Oreg r -> fprintf fmt "%a" register r
    | Oabs l -> fprintf fmt "%a" label l
    | Oind (i0, r0, r1, i1) ->
        fprintf fmt "%a(%a, %a, %d)" immediate i0 register r0 register r1 i1


  let operand_opt fmt = function
    | None   -> fprintf fmt ""
    | Some o -> fprintf fmt ", %a" operand o

  let instr fmt = function
    | Add(i, o1, o2) ->
          fprintf fmt "add%a %a, %a" int_to_size i operand o1 operand o2
    | Sub(i, o1, o2) ->
          fprintf fmt "sub%a %a, %a" int_to_size i operand o1 operand o2
    | Lea(i,o1, o2) ->
          fprintf fmt "lea%a %a, %a" int_to_size i operand o1 operand o2
    | Inc(i, o) ->
          fprintf fmt "inc%a %a" int_to_size i operand o
    | Dec(i, o) ->
          fprintf fmt "dec%a %a" int_to_size i operand o
    | Not(i,o) ->
          fprintf fmt "not%a %a" int_to_size i operand o
    | And(i, o1, o2) ->
          fprintf fmt "and%a %a, %a" int_to_size i operand o1 operand o2
    | Or(i, o1, o2)  ->
          fprintf fmt "or%a %a, %a" int_to_size i operand o1 operand o2
    | Xor(i, o1, o2) ->
          fprintf fmt "xor%a %a, %a" int_to_size i operand o1 operand o2
    | Neg(i, o) ->
          fprintf fmt "add%a %a" int_to_size i operand o
    | Sal(i, o1, o2) ->
          fprintf fmt "sal%a %a, %a" int_to_size i operand o1 operand o2
    | Sar(i, o1, o2) ->
          fprintf fmt "sar%a %a, %a" int_to_size i operand o1 operand o2
    | Shr(i, o1, o2) ->
          fprintf fmt "shr%a %a, %a" int_to_size i operand o1 operand o2
    | Imul(i, o1, o2, o3) ->
          fprintf fmt "imul%a %a%a%a" int_to_size i operand o1
                                     operand_opt o2 operand_opt o3
    | Idiv(i, o) ->
          fprintf fmt "idiv%a %a" int_to_size i operand o
    | Div(i, o) ->
          fprintf fmt "div%a %a" int_to_size i operand o
    | Cqto ->
          fprintf fmt "cqto"
    | Cltd->
          fprintf fmt "cltd"
    | Cmp(i, o1, o2) ->
          fprintf fmt "cmp%a %a, %a" int_to_size i operand o1 operand o2
    | Test(i, o1, o2) ->
          fprintf fmt "test%a %a, %a" int_to_size i operand o1 operand o2
    | Call l->
          fprintf fmt "call %a" label l
    | Ret ->
          fprintf fmt "ret"
    | Push (i,o) ->
          fprintf fmt "push%a %a" int_to_size i operand o
    | Pop (i, o)->
          fprintf fmt "pop%a %a" int_to_size i operand o
    | Movabs(i, o1, o2) ->
          fprintf fmt "movabsq%a %a, %a" int_to_size i operand o1 operand o2
    | Mov(i, o1, o2) ->
          fprintf fmt "mov%a %a, %a" int_to_size i operand o1 operand o2
    | Movs(i1, i2, o1, o2) ->
          fprintf fmt "movs%a%a %a, %a" int_to_size i1 int_to_size i2 operand o1 operand o2
    | Movz(i1, i2, o1, o2) ->
          fprintf fmt "movz%a%a %a, %a" int_to_size i1 int_to_size i2 operand o1 operand o2

  let expr fmt e=
      match e with
      | Eint i -> fprintf fmt "%d" i
      | Estr s -> fprintf fmt "%s" (preproc_str s)
      | Elab l -> fprintf fmt "%a" label l


  let jump fmt j=
      match j with
        E  -> fprintf fmt "e"
      | Ne -> fprintf fmt "ne"
      | S -> fprintf fmt "s"
      | Ns -> fprintf fmt "ns"
      | G -> fprintf fmt "g"
      | Ge -> fprintf fmt "ge"
      | L -> fprintf fmt "l"
      | Le -> fprintf fmt "le"
      | A -> fprintf fmt "a"
      | Ae -> fprintf fmt "ae"
      | B -> fprintf fmt "b"
      | Be -> fprintf fmt "be"

  let dir fmt d=
      match d with
        Ascii     -> fprintf fmt ".ascii"
      | Asciz     -> fprintf fmt ".asciz"
      | Long      -> fprintf fmt ".long"
      | String    -> fprintf fmt ".string"
      | Zero      -> fprintf fmt ".zero"
      | Space     -> fprintf fmt ".space"
      | Bss       -> fprintf fmt ".bss"
      | Globl     -> fprintf fmt ".globl"
      | Unknown u -> fprintf fmt "%s" u

  let dir_instruction fmt (d, el)=
      let pp_sep fmt ()= fprintf fmt ", " in
      fprintf fmt "%a @[%a@]" dir d (pp_print_list ~pp_sep expr) el

  let text_instr fmt ti =
      match ti with
        Tbranch l ->
          fprintf fmt "\tjmp %a"  label l
      | Tjump(j, l) ->
          fprintf fmt "\tj%a %a" jump j label l
      | Tinstr i ->
          fprintf fmt "\t%a" instr i
      | Tlabel l ->
          fprintf fmt "%a:" label l
      | Tdir d ->
          fprintf fmt "\t%a" dir_instruction d
      | Tassert e->
          fprintf fmt "#@@ assert %s" e
      | Tmassert me ->
          fprintf fmt "/*@@ assert %s@@*/" me

  let data_instr fmt (Ddecl(l, dil)) =
    let pp_sep fmt () = fprintf fmt "@\n" in
    fprintf fmt "%a:@\n\t@[%a@]" label l (pp_print_list ~pp_sep dir_instruction) dil


  let section fmt s =
      let pp_sep fmt () = fprintf fmt "@\n" in
      match s with
        Stext til ->
          fprintf fmt "\t.text\n%a\n" (pp_print_list ~pp_sep text_instr) til
      | Sdata dil ->
          fprintf fmt "\t.data\n%a\n" (pp_print_list ~pp_sep data_instr) dil

  let afile fmt f =
    let pp_sep fmt () = fprintf fmt "@\n@\n" in
    fprintf fmt "@[%a@]" (pp_print_list ~pp_sep section) f

  let print_file file =
    printf "@[%a@]" afile file
end
