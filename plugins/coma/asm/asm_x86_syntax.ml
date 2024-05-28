open Why3

type register = { register_name: string;
                  register_size: int }

type label = string * Loc.position

type immediate =
  | Ilab of label
  | Iint of int

type operand =
  | Oimm of immediate
  | Oreg of register
  | Oabs of label
  | Oind of immediate * register * register * int

type instr =
  | Add  of int * operand * operand
  | Sub  of int * operand * operand
  | Lea  of int * operand * operand
  | Inc  of int * operand
  | Dec  of int * operand
  | Not  of int * operand
  | And  of int * operand * operand
  | Or   of int * operand * operand
  | Xor  of int * operand * operand
  | Neg  of int * operand
  | Sal  of int * operand * operand
  | Sar  of int * operand * operand
  | Shr  of int * operand * operand
  | Imul of int * operand * operand option * operand option
  | Idiv of int * operand
  | Div  of int * operand
  | Cqto | Cltd
  | Cmp  of int * operand * operand
  | Test of int * operand * operand
  | Call of label
  | Ret
  | Push   of int * operand
  | Pop    of int * operand
  | Movabs of int * operand * operand
  | Mov    of int * operand * operand
  | Movs   of int * int * operand * operand
  | Movz   of int * int * operand * operand

type expr =
  | Eint of int
  | Estr of string
  | Elab of label


type jump =
  | E | Ne | S | Ns
  | G | Ge | L | Le
  | A | Ae | B | Be


type dir =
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

type text_instr_desc =
  | Tbranch  of label
  | Tjump    of jump * label
  | Tlabel   of label
  | Tinstr   of instr
  | Tdir     of dir_instruction
  | Tassert  of string
  | Tmassert of string

type text_instr = {text_instr_desc: text_instr_desc;
                   text_instr_loc: Loc.position}

type data_instr_desc =
  | Ddecl of label * dir_instruction list

type data_instr = {data_instr_desc: data_instr_desc;
                   data_instr_loc: Loc.position}

type section =
  | Stext of text_instr list
  | Sdata of data_instr list

type file = Coma_syntax.pdecl list * section list

module PP = struct
  open Format

  let string_buffer  = Buffer.create 1024

  let pp_nl   fmt () = fprintf fmt "@\n"
  let pp_nlnl fmt () = fprintf fmt "@\n@\n"

  let preproc_str s =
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

  let int_to_size fmt = function
    | 0  -> ()
    | 8  -> fprintf fmt "%s" "b"
    | 16 -> fprintf fmt "%s" "w"
    | 32 -> fprintf fmt "%s" "l"
    | 64 -> fprintf fmt "%s" "q"
    | _  -> assert false

  let register fmt r =
    fprintf fmt "%%%s" r.register_name

  let label fmt (l, _)=
    fprintf fmt "%s" l

  let immediate fmt i=
    match i with
    | Iint n -> fprintf fmt "%d" n
    | Ilab (l, _) -> fprintf fmt "%s" l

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
    | Cltd ->
        fprintf fmt "cltd"
    | Cmp(i, o1, o2) ->
        fprintf fmt "cmp%a %a, %a" int_to_size i operand o1 operand o2
    | Test(i, o1, o2) ->
        fprintf fmt "test%a %a, %a" int_to_size i operand o1 operand o2
    | Call l ->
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

  let expr fmt = function
    | Eint i -> fprintf fmt "%d" i
    | Estr s -> fprintf fmt "%s" (preproc_str s)
    | Elab l -> fprintf fmt "%a" label l


  let jump fmt = function
    | E  -> fprintf fmt "e"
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

  let dir fmt = function
    | Ascii     -> fprintf fmt ".ascii"
    | Asciz     -> fprintf fmt ".asciz"
    | Long      -> fprintf fmt ".long"
    | String    -> fprintf fmt ".string"
    | Zero      -> fprintf fmt ".zero"
    | Space     -> fprintf fmt ".space"
    | Bss       -> fprintf fmt ".bss"
    | Globl     -> fprintf fmt ".globl"
    | Unknown u -> fprintf fmt "%s" u

  let dir_instruction fmt (d, el) =
    let pp_sep fmt () = fprintf fmt ", " in
    fprintf fmt "%a @[%a@]" dir d (pp_print_list ~pp_sep expr) el

  let text_instr fmt ti =
    match ti.text_instr_desc with
    | Tbranch l   -> fprintf fmt "\tjmp %a"  label l
    | Tjump(j, l) -> fprintf fmt "\tj%a %a" jump j label l
    | Tinstr i    -> fprintf fmt "\t%a" instr i
    | Tlabel l    -> fprintf fmt "%a:" label l
    | Tdir d      -> fprintf fmt "\t%a" dir_instruction d
    | Tassert e   -> fprintf fmt "#@@ assert %s" e
    | Tmassert me -> fprintf fmt "/*@@ assert %s@@*/" me

  let data_instr fmt d =
    match d.data_instr_desc with
      Ddecl(l, dil) ->
        fprintf fmt "%a:@\n\t@[%a@]"
          label l
          (pp_print_list ~pp_sep:pp_nl dir_instruction) dil

  let section fmt s =
      match s with
      | Stext til ->
          fprintf fmt "\t.text@\n%a@\n"
            (pp_print_list ~pp_sep:pp_nl text_instr) til
      | Sdata dil ->
          fprintf fmt "\t.data@\n%a@\n"
            (pp_print_list ~pp_sep:pp_nl data_instr) dil

  let afile fmt f =
    fprintf fmt "@[%a@]" (pp_print_list ~pp_sep:pp_nlnl section) f

  let print_file file =
    printf "@[%a@]" afile file
end


module Model = struct
  open Asm_model
  let f = function
    | Ret ->
        Mins("ret", None, false, [])
    | Cltd ->
        Mins("cltd", None, false, [])
    | Cqto ->
        Mins("cqto", None, false, [])
    | Neg(_, Oreg r) ->
        let l = [MOreg r.register_name] in
        Mins("neg", Some r.register_name, true, l)
    | Inc(_, Oreg r) ->
        let l = [MOreg r.register_name] in
        Mins("inc", Some r.register_name, true, l)
    | Dec(_, Oreg r) ->
        let l = [MOreg r.register_name] in
        Mins("dec", Some r.register_name, true, l)
    | Not(_, Oreg r) ->
        let l = [MOreg r.register_name] in
        Mins("not", Some r.register_name, true, l)
    | Idiv(_, Oreg r) ->
        let l = [MOreg r.register_name] in
        Mins("idiv", Some r.register_name, true, l)
    | Div(_, Oreg r) ->
        let l = [MOreg r.register_name] in
        Mins("div", Some r.register_name, true, l)
    | Imul(_, Oreg r, None, None) ->
        let l = [MOreg r.register_name] in
        Mins("imul1", Some r.register_name, true, l)
    | Imul(_, Oreg r, Some (Oreg r1), None) ->
        let l = [MOreg r.register_name; MOreg r1.register_name] in
        Mins("imul2", Some r1.register_name, true, l)
    | Imul(_, Oimm (Iint i), Some (Oreg r1), Some (Oreg r2)) ->
        let l = [MOimm i; MOreg r1.register_name; MOreg r2.register_name] in
        Mins("imul3", Some r2.register_name, true, l)
    | Push _ -> assert false
    | Pop  _ -> assert false

    | Add(_, Oreg r1, Oreg r2) ->
        let l = [MOreg r1.register_name; MOreg r2.register_name] in
        Mins("add", Some r2.register_name, true, l)
    | Add(_, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("add", Some r2.register_name, true, l)
    | Sub(_, Oreg r1, Oreg r2) ->
        let l = [MOreg r1.register_name; MOreg r2.register_name] in
        Mins("sub", Some r2.register_name, true, l)
    | Sub(_, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("sub", Some r2.register_name, true, l)
    | Xor(_, Oreg r1, Oreg r2) ->
        let l = [MOreg r1.register_name; MOreg r2.register_name] in
        Mins("xor", Some r2.register_name, true, l)
    | Xor(_, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("xor", Some r2.register_name, true, l)
    | And(_, Oreg r1, Oreg r2) ->
        let l = [MOreg r1.register_name; MOreg r2.register_name] in
        Mins("and", Some r2.register_name, true, l)
    | And(_, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("and", Some r2.register_name, true, l)
    | Or(_, Oreg r1, Oreg r2) ->
        let l = [MOreg r1.register_name; MOreg r2.register_name] in
        Mins("or", Some r2.register_name, true, l)
    | Or(_, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("or", Some r2.register_name, true, l)

    | Cmp(_, Oreg r1, Oreg r2) ->
        let l = [MOreg r1.register_name; MOreg r2.register_name] in
        Mins("cmp", None, true, l)
    | Cmp(_, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("cmp", None, true, l)
    | Test(_, Oreg r1, Oreg r2) ->
        let l = [MOreg r1.register_name; MOreg r2.register_name] in
        Mins("test", None, true, l)
    | Test(_, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("test", None, true, l)

    | Sal(_, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("sal", Some r2.register_name, true, l)
    | Sar(_, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("sar", Some r2.register_name, true, l)
    | Shr(_, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("shr", Some r2.register_name, true, l)

    | Movabs(_, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("movabs", Some r2.register_name, false, l)
    | Lea(_, Oind(Iint i1, r0, r1, i2), Oreg r2) ->
        let l = [
          MOimm i1;
          MOreg r0.register_name;
          MOreg r1.register_name;
          MOimm i2;
          MOreg r1.register_name;
          MOreg r2.register_name ] in
        Mins("lea", Some r2.register_name, false, l)
    | Mov(_, Oreg r1, Oreg r2) ->
        let l = [MOreg r1.register_name; MOreg r2.register_name] in
        Mins("mov", Some r2.register_name, false, l)
    | Mov(_, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("mov", Some r2.register_name, false, l)
    | Movs(_, _, Oreg r1, Oreg r2) ->
        let l = [MOreg r1.register_name; MOreg r2.register_name] in
        Mins("movs", Some r2.register_name, false, l)
    | Movs(_, _, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("movs", Some r2.register_name, false, l)
    | Movz(_, _, Oreg r1, Oreg r2) ->
        let l = [MOreg r1.register_name; MOreg r2.register_name] in
        Mins("movz", Some r2.register_name, false, l)
    | Movz(_, _, Oimm (Iint n), Oreg r2) ->
        let l = [MOimm n; MOreg r2.register_name] in
        Mins("movz", Some r2.register_name, false, l)


    | _ -> assert false

    (* | Sub(i, o1, o2) ->
        "sub",
        fprintf fmt "sub%a %a, %a" int_to_size i operand o1 operand o2
    | Lea(i,o1, o2) ->
        "lea",
        fprintf fmt "lea%a %a, %a" int_to_size i operand o1 operand o2
    | Inc(i, o) ->
        "",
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
    | Cltd ->
        fprintf fmt "cltd"
    | Cmp(i, o1, o2) ->
        fprintf fmt "cmp%a %a, %a" int_to_size i operand o1 operand o2
    | Test(i, o1, o2) ->
        fprintf fmt "test%a %a, %a" int_to_size i operand o1 operand o2
    | Call l ->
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
        fprintf fmt "movz%a%a %a, %a" int_to_size i1 int_to_size i2 operand o1 operand o2 *)
end
