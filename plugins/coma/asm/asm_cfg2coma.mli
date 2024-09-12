open Why3

val transl :
  'instr Asm_syntax.cfg ->
  (Ident.ident -> Ident.ident) ->
  'instr Asm_model.model ->
  (loc:Loc.position -> string -> Ptree.term) ->
  ('instr -> Loc.position) ->
  Coma_syntax.pdefn list

