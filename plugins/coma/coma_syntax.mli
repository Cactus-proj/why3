type pparam =
  | PPt of Why3.Ptree.ident
  | PPv of Why3.Ptree.ident * Why3.Ptree.pty
  | PPr of Why3.Ptree.ident * Why3.Ptree.pty
  | PPc of
      Why3.Ptree.ident * Why3.Ptree.ident list * pparam list

type pexpr = {
  pexpr_desc : pexpr_desc;
  pexpr_loc : Why3.Loc.position;
}

and pexpr_desc =
  | PEsym of Why3.Ptree.ident
  | PEapp of pexpr * pargument
  | PElam of pparam list * pexpr
  | PEdef of pexpr * bool * pdefn list
  | PEset of pexpr * (Why3.Ptree.ident * Why3.Ptree.term) list
  | PElet of
      pexpr
      * (Why3.Ptree.ident
        * Why3.Ptree.term
        * Why3.Ptree.pty
        * bool)
        list
  | PEcut of Why3.Ptree.term * pexpr
  | PEbox of pexpr
  | PEwox of pexpr
  | PEany

and pargument =
  | PAt of Why3.Ptree.pty
  | PAv of Why3.Ptree.term
  | PAr of Why3.Ptree.ident
  | PAc of pexpr

and pdefn = {
  pdefn_desc : pdefn_desc;
  pdefn_loc : Why3.Loc.position;
}

and pdefn_desc = {
  pdefn_name : Why3.Ptree.ident;
  pdefn_writes : Why3.Ptree.ident list;
  pdefn_params : pparam list;
  pdefn_body : pexpr;
}

type use =
  | Puseexport of Why3.Ptree.qualid
  | Puseimport of
      bool * Why3.Ptree.qualid * Why3.Ptree.ident option

type pfile = use list * pdefn list
type hsymbol = { hs_name : Why3.Ident.ident }

val create_hsymbol : Why3.Ident.preid -> hsymbol

type param =
  | Pt of Why3.Ty.tvsymbol
  | Pv of Why3.Term.vsymbol
  | Pr of Why3.Term.vsymbol
  | Pc of (hsymbol * Why3.Term.vsymbol list * param list)

type expr =
  | Esym of hsymbol
  | Eapp of expr * argument
  | Elam of param list * expr
  | Edef of expr * bool * defn list
  | Eset of expr * (Why3.Term.vsymbol * Why3.Term.term) list
  | Elet of
      expr * (Why3.Term.vsymbol * Why3.Term.term * bool) list
  | Ecut of Why3.Term.term * expr
  | Ebox of expr
  | Ewox of expr
  | Eany
  | Edot

and argument =
  | At of Why3.Ty.ty
  | Av of Why3.Term.term
  | Ar of Why3.Term.vsymbol
  | Ac of expr

and defn = hsymbol * Why3.Term.vsymbol list * param list * expr

val pr : Why3.Ident.ident_printer
val pp_osp : Format.formatter -> bool -> unit
val pp_sp_nl2 : Format.formatter -> unit -> unit
val pp_tv : Format.formatter -> Why3.Ty.tvsymbol -> unit
val pp_ty : Format.formatter -> Why3.Ty.ty -> unit
val pp_hs : Format.formatter -> hsymbol -> unit
val pp_term : Format.formatter -> Why3.Term.term -> unit
val pp_ofty : Format.formatter -> Why3.Ty.ty -> unit
val pp_pval : Format.formatter -> Why3.Term.vsymbol -> unit
val pp_eqto : Format.formatter -> bool -> unit

val pp_var :
  bool -> Format.formatter -> Why3.Term.vsymbol -> unit

val pp_hdl :
  Format.formatter ->
  hsymbol * Why3.Term.vsymbol list * param list ->
  unit

val pp_prew :
  Format.formatter -> Why3.Term.vsymbol list -> unit

val pp_prms : Format.formatter -> param list -> unit
val pp_param : Format.formatter -> param -> unit

val pp_set :
  Format.formatter ->
  (Why3.Term.vsymbol * Why3.Term.term) list ->
  unit

val pp_let :
  Format.formatter ->
  (Why3.Term.vsymbol * Why3.Term.term * bool) list ->
  unit

val pp_expr : Format.formatter -> expr -> unit
val pp_arg : Format.formatter -> argument -> unit
val pp_def : bool -> Format.formatter -> defn -> unit

val pp_defs_block :
  bool -> Format.formatter -> defn list -> unit

val pp_def_list : Format.formatter -> defn list -> unit
