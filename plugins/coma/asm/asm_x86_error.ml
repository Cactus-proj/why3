exception Lexing_error of string
exception Parsing_error of string

(* TODO: remove locations *)

let () = Why3.Exn_printer.register (fun fmt exn -> match exn with
 | Lexing_error  s -> Format.fprintf fmt "lexical error: %s" s
 | Parsing_error s -> Format.fprintf fmt "syntax error: %s" s
 | _ -> raise exn)

let unclosed_string line =
  raise (Lexing_error (Printf.sprintf ("Error in line %d: unclosed string.\n") line))

let unclosed_comment line =
  raise (Lexing_error (Printf.sprintf "Error in line %d: unclosed comment.\n" line))

let illegal_escape_char line c=
  raise (Lexing_error ((Printf.sprintf "Error in line %d: illegal escape character " line) ^ String.make 1 c ^".\n" ))

let unknown_char line c =
  raise (Lexing_error (Printf.sprintf "Error in line %d: unknown character. Code : %d\n" line (Char.code c)))

let unclosed_assertions line =
  raise (Lexing_error (Printf.sprintf "Error in line %d: unclosed assertions.\n" line))


let unknown_size line s =
  raise (Lexing_error (Printf.sprintf "Error in line %d: unknown size \"%s\".\n" line s))

let undefined_back_ref line l =
  raise (Parsing_error (Printf.sprintf "Error in line %d : undefined backward reference to label \"%c:\".\n" line  l))
