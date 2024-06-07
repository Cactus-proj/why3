open Why3

(* The type of tokens. *)

type token = 
  | WRITES
  | WITH
  | WHILE
  | VARIANT
  | VAL
  | USE
  | UNDERSCORE
  | UIDENT of (string)
  | TYPE
  | TRY
  | TRUE
  | TO
  | THEORY
  | THEN
  | STRING of (string)
  | SO
  | SKIP
  | SEMICOLON
  | SCOPE
  | RIGHTSQ_QUOTE of (string)
  | RIGHTSQ
  | RIGHTPAR_USCORE of (string)
  | RIGHTPAR_QUOTE of (string)
  | RIGHTPAR
  | RIGHTBRC
  | RETURNS
  | RETURN
  | REQUIRES
  | REF
  | REC
  | REAL of (Number.real_constant)
  | READS
  | RANGE
  | RAISES
  | RAISE
  | QUOTE_LIDENT of (string)
  | PURE
  | PRIVATE
  | PREDICATE
  | POSITION of (Loc.position)
  | PARTIAL
  | PARAM
  | OR
  | OPPREF of (string)
  | OP4 of (string)
  | OP3 of (string)
  | OP2 of (string)
  | OP1 of (string)
  | OLD
  | NOT
  | MUTABLE
  | MODULE
  | MINUS
  | META
  | MATCH
  | LTGT
  | LT
  | LRARROW
  | LIDENT of (string)
  | LET
  | LEMMA
  | LEFTSQBAR
  | LEFTSQ
  | LEFTPAR
  | LEFTBRC
  | LARROW
  | LABEL
  | INVARIANT
  | INTEGER of (Number.int_constant)
  | INDUCTIVE
  | IN
  | IMPORT
  | IF
  | HALT
  | GT
  | GOAL
  | GHOST
  | FUNCTION
  | FUN
  | FORALL
  | FOR
  | FLOAT
  | FI
  | FALSE
  | EXPORT
  | EXISTS
  | EXCEPTION
  | EQUALARROW
  | EQUAL
  | EPSILON
  | EOF
  | ENSURES
  | END
  | ELSE
  | DOWNTO
  | DOTDOT
  | DOT
  | DONE
  | DO
  | DIVERGES
  | CORE_UIDENT of (string)
  | CORE_LIDENT of (string)
  | CONTINUE
  | CONSTANT
  | COMMA
  | COLON
  | COINDUCTIVE
  | CLONE
  | CHECK
  | BY
  | BREAK
  | BEGIN
  | BARRIGHTSQ
  | BARBAR
  | BAR
  | AXIOM
  | ATTRIBUTE of (string)
  | AT
  | ASSUME
  | ASSERT
  | AS
  | ARROW
  | ANY
  | AND
  | AMPAMP
  | AMP
  | ALIAS
  | ABSURD
  | ABSTRACT

(* This exception is raised by the monolithic API functions. *)

exception Error

(* The monolithic API. *)

val prog: (Lexing.lexbuf -> token) -> Lexing.lexbuf -> (While_syntax.prog)

val dummy: (Lexing.lexbuf -> token) -> Lexing.lexbuf -> (unit)

module MenhirInterpreter : sig
  
  (* The incremental API. *)
  
  include MenhirLib.IncrementalEngine.INCREMENTAL_ENGINE
    with type token = token
  
end

(* The entry point(s) to the incremental API. *)

module Incremental : sig
  
  val prog: Lexing.position -> (While_syntax.prog) MenhirInterpreter.checkpoint
  
  val dummy: Lexing.position -> (unit) MenhirInterpreter.checkpoint
  
end
