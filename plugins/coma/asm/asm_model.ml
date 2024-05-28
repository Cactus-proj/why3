type op =
  | MOreg of string
  | MOimm of int

type model_codom =
  | Mins of string *            (* instr name    *)
            string option *     (* modified reg  *)
            bool *              (* flags?        *)
            op list             (* args register *)
  | Mjmp of int                 (* TODO *)

type 'instr model = 'instr -> model_codom
