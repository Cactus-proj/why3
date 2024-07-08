type op =
  | MOreg of string
  | MOimm of int

type j =
  | Jif of string * string
  | J   of string

type logic =
    | Lassert    of string
    | Lassume    of string
    | Lhavoc     of string
    | Linvariant of string

type model_codom =
  | Mins of string *            (* instr name    *)
            string option *     (* modified reg  *)
            bool *              (* flags?        *)
            op list             (* args register *)
  | Mjmp of j                   (* TODO *)
  | Mlog of logic

type 'instr model = 'instr -> model_codom
