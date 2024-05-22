open Asm_x86_syntax
open Lexing


let file =
  let file = ref None in
  let set_file s =
    if not (Filename.check_suffix s ".s") then
      raise (Arg.Bad "no .s extension");
    file := Some s
  in
  ignore(set_file (Sys.argv).(1));
  match !file with
  Some f -> f
  | None -> failwith "unexpected error NONE"

let () =
  let c = open_in file in
  let lb = Lexing.from_channel c in
  try
    let f = Asm_x86_parser.file Asm_x86_lexer.token lb in
(*     PP.print_file f;
 *)    close_in c
  with
  | Asm_x86_error.Lexing_error s ->
    Printf.eprintf "lexical error: %s\n." s;
    exit 1
