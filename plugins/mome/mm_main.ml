(********************************************************************)
(*                                                                  *)
(*  The Why3 Verification Platform   /   The Why3 Development Team  *)
(*  Copyright 2010-2025 --  Inria - CNRS - Paris-Saclay University  *)
(*                                                                  *)
(*  This software is distributed under the terms of the GNU Lesser  *)
(*  General Public License version 2.1, with the special exception  *)
(*  on linking described in file LICENSE.                           *)
(*                                                                  *)
(********************************************************************)

open Why3
open Wstdlib
(*
open Term
open Theory
open Pmodule
open Coma_logic
open Coma_syntax
open Coma_typing
open Ptree
*)

let _debug = Debug.register_flag "cvl" ~desc:"CVL@ plugin@ debug@ flag."

let mm_language = Env.register_language Pmodule.mlw_language (fun x -> x)

let read_channel_mm _env _path file c =
  let _ast = Mm_lexer.parse_channel file c in
(*
  if Debug.test_flag Typing.debug_parse_only then Mstr.empty else
  fst (List.fold_left (read_module env path) (Mstr.empty, Mstr.empty) ast)
*)
  Mstr.empty

let () = Env.register_format mm_language "mm" ["mm"] read_channel_mm
  ~desc:"Coma verification language"
