
(*

open Why3

type value =
  | Vterm of Term.term
  | Vclosure of (environment -> value -> value) (* a voir *)

and environment = Term.Mvs value

let rec eval (env: environment) (e :expr) (l:args) : value
  match e with
    | Edef ... ->

*)
