" Vim syntax file
" Language:     Why3
" Filenames:    *.coma *.cm
"
" Adapted from syntax file for Ocaml

" For version 5.x: Clear all syntax items
" For version 6.x: Quit when a syntax file was already loaded
if version < 600
  syntax clear
elseif exists("b:current_syntax") && b:current_syntax == "coma"
  finish
endif

" Why3 is case sensitive.
syn case match

" " Script headers highlighted like comments
" syn match    comaComment   "^#!.*"

" lowercase identifier - the standard way to match
syn match    comaLCIdentifier /\<\(\l\|_\)\(\w\|'\)*\>/

syn match    comaKeyChar    "|"

" Errors
syn match    comaBraceErr   "}"
syn match    comaBrackErr   "\]"
syn match    comaParenErr   ")"

syn match    comaCommentErr "=\]"

syn match    comaCountErr   "\<downto\>"
syn match    comaCountErr   "\<to\>"

syn match    comaDoErr      "\<do\>"
"syn match    comaDoneErr    "\<done\>"
syn match    comaThenErr    "\<then\>"
syn match    comaWithErr    "\<with\>"
syn match    comaTheoryErr  "\<theory\>"
syn match    comaModuleErr  "\<module\>"
syn match    comaEndErr     "\<end\>"

" Some convenient clusters
syn cluster  comaAllErrs contains=comaBraceErr,comaBrackErr,comaParenErr,comaCommentErr,comaDoErr,comaWithErr,comaEndErr,comaThenErr,comaTheoryErr,comaModuleErr

syn cluster  comaContained contains=comaTodo,comaImport,comaExport,comaTheoryContents,comaModuleContents,comaScopeContents,comaModuleKeyword
" ,comaPreDef,comaModParam,comaModParam1,comaPreMPRestr,comaMPRestr,comaMPRestr1,comaMPRestr2,comaMPRestr3,comaModRHS,comaFuncWith,comaFuncStruct,comaModTypeRestr,comaModTRWith,comaWith,comaWithRest,comaModType,comaFullMod,comaVal

" Enclosing delimiters
syn region   comaEncl transparent matchgroup=comaKeyChar start="(" matchgroup=comaKeyChar end=")" contains=ALLBUT,@comaContained,comaParenErr
syn region   comaEncl transparent matchgroup=comaKeyChar start="{" matchgroup=comaKeyChar end="}"  contains=ALLBUT,@comaContained,comaBraceErr
syn region   comaEncl transparent matchgroup=comaKeyChar start="\[" matchgroup=comaKeyChar end="\]" contains=ALLBUT,@comaContained,comaBrackErr

" Comments
syn region   comaComment matchgroup=comaCommentToken start="\[=" matchgroup=comaCommentToken end="=\]" contains=comaComment,comaTodo
syn region   comaLineComment matchgroup=comaCommentToken start="--" end="\n" contains=comaTodo

syn keyword  comaTodo contained TODO FIXME XXX NOTE ERROR FAIL NEW

" Blocks
syn region   comaNone matchgroup=comaKeyword start="\<try\>" matchgroup=comaKeyword end="\<with\>" contains=ALLBUT,@comaContained,comaWithErr
syn region   comaNone matchgroup=comaKeyword start="\<if\>" matchgroup=comaKeyword end="\<then\>" contains=ALLBUT,@comaContained,comaThenErr
syn region   comaNone matchgroup=comaKeyword start="\<\(while\|for\)\>" matchgroup=comaKeyword end="\<do\>" contains=ALLBUT,@comaContained,comaDoErr

" Theories and modules

syn region   comaTheory matchgroup=comaKeyword start="\<theory\>" matchgroup=comaModSpec end="\<\u\(\w\|'\)*\>" contains=@comaAllErrs,comaComment skipwhite skipempty nextgroup=comaModuleContents
syn region   comaModule matchgroup=comaKeyword start="\<module\>" matchgroup=comaModSpec end="\<\u\(\w\|'\)*\>" contains=@comaAllErrs,comaComment skipwhite skipempty nextgroup=comaModuleContents
syn region   comaScope matchgroup=comaKeyword start="\<scope\>" matchgroup=comaModSpec end="\<\u\(\w\|'\)*\>" contains=@comaAllErrs,comaComment,comaImport skipwhite skipempty nextgroup=comaModuleContents

syn region   comaModuleContents start="" matchgroup=comaModSpec end="\<end\>" contained contains=ALLBUT,@comaContained,comaEndErr,comaTheory,comaModule

syn region   comaNone matchgroup=comaKeyword start="\<\(use\|clone\)\>" matchgroup=comaModSpec end="\<\(\w\+\.\)*\u\(\w\|'\)*\>" contains=@comaAllErrs,comaComment,comaString,comaImport,comaExport
syn keyword  comaExport contained export
syn keyword  comaImport contained import

syn region   comaNone matchgroup=comaKeyword start="\<import\>" matchgroup=comaModSpec end="\<\(\u\(\w\|'\)*\.\)*\u\(\w\|'\)*\>" contains=@comaAllErrs,comaComment

syn region   comaNone matchgroup=comaKeyword start="\<\(axiom\|lemma\|goal\)\>" matchgroup=comaNone end="\<\w\(\w\|'\)\>\|" contains=@comaAllErrs,comaComment

syn keyword  comaKeyword  abstract and any as assert assume break by
syn keyword  comaKeyword  coinductive constant continue
syn keyword  comaKeyword  do else epsilon exists exception
syn keyword  comaKeyword  forall fun function ghost
syn keyword  comaKeyword  if in inductive
syn keyword  comaKeyword  label let
syn keyword  comaKeyword  meta model mutable not
syn keyword  comaKeyword  partial predicate private
syn keyword  comaKeyword  raise rec return so sub then type
syn keyword  comaKeyword  val when where while with

syn keyword  comaBoolean  true false

syn keyword  comaType     bool float int list map option real range
syn keyword  comaType     array ref unit

syn keyword  comaSpec     absurd alias diverges ensures invariant
syn keyword  comaSpec     pure raises reads replies requires returns variant writes
syn keyword  comaSpec     at old

syn match    comaConstructor  "(\s*)"
syn match    comaConstructor  "\u\(\w\|'\)*\>"
syn match    comaModPath      "\u\(\w\|'\)*\."he=e-1

syn region   comaNone matchgroup=comaKeyword start="\<out\>" matchgroup=comaConstructor end="\<\(\l\|\u\)\(\w\|'\)*\>" contains=@comaAllErrs,comaComment

syn region   comaString       start=+"+ skip=+\\\\\|\\"+ end=+"+

"syn match    comaOperator     "\.\."
syn match    comaOperator     "=>"
syn match    comaOperator     "->"
syn match    comaOperator     "<->\?"
syn match    comaOperator     "/\\"
syn match    comaOperator     "\\/"
syn match    comaOperator     "&&"
syn match    comaOperator     "<>"
syn match    comaOperator     ":="
syn match    comaKeyChar      "|"
syn match    comaKeyChar      ";"
" FIXME? is this too inefficient?
syn match    comaOperator     "[^<>~=:+*/%$&@^.|#!?]=[^<>~=:+*/%$&@^.|#!?]"ms=s+1,me=e-1
syn match    comaOperator                         "^=[^<>~=:+*/%$&@^.|#!?]"me=e-1
syn match    comaOperator     "[^<>~=:+*/%$&@^.|#!?]=$"ms=s+1

syn match    comaAnyVar       "\<_\>"

syn match    comaNumber        "\<-\=\d\(_\|\d\)*\>"
syn match    comaNumber        "\<-\=0[x|X]\(\x\|_\)\+\>"
syn match    comaNumber        "\<-\=0[o|O]\(\o\|_\)\+\>"
syn match    comaNumber        "\<-\=0[b|B]\([01]\|_\)\+\>"
syn match    comaFloat         "\<-\=\d\+[eE][-+]\=\d\+\>"
syn match    comaFloat         "\<-\=\d\+\.\d*\([eE][-+]\=\d\+\)\=\>"
syn match    comaFloat         "\<-\=0[x|X]\x\+\.\?\x*[pP][-+]\=\d\+\>"

" Synchronization
syn sync minlines=50
syn sync maxlines=500

"syn sync match comaDoSync      grouphere  comaDo      "\<do\>"
"syn sync match comaDoSync      groupthere comaDo      "\<done\>"

"syn sync match comaEndSync     grouphere  comaEnd     "\<\(begin\|match\|try\)\>"
"syn sync match comaEndSync     groupthere comaEnd     "\<end\>"

syn sync match comaTheorySync  grouphere  comaTheory  "\<theory\>"
syn sync match comaTheorySync  groupthere comaTheory  "\<end\>"

syn sync match comaModuleSync  grouphere  comaModule  "\<module\>"
syn sync match comaModuleSync  groupthere comaModule  "\<end\>"

syn sync match comaScopeSync   grouphere  comaScope   "\<scope\>"
syn sync match comaScopeSync   groupthere comaScope   "\<end\>"

" Define the default highlighting.
" For version 5.7 and earlier: only when not done already
" For version 5.8 and later: only when an item doesn't have highlighting yet
if version >= 508 || !exists("did_coma_syntax_inits")
  if version < 508
    let did_coma_syntax_inits = 1
    command -nargs=+ HiLink hi link <args>
  else
    command -nargs=+ HiLink hi def link <args>
  endif

  HiLink comaBraceErr	   Error
  HiLink comaBrackErr	   Error
  HiLink comaParenErr	   Error
  HiLink comaCommentErr     Error
  HiLink comaCountErr	   Error
  HiLink comaDoErr	   Error
  HiLink comaDoneErr	   Error
  HiLink comaEndErr	   Error
  HiLink comaThenErr	   Error
  HiLink comaTheoryErr	   Error
  HiLink comaModuleErr	   Error

  HiLink comaComment	   Comment
  HiLink comaLineComment   Comment
  HiLink comaCommentToken  CommentAlt

  HiLink comaModPath	   Include
  HiLink comaModSpec	   Include
  HiLink comaImport	   Keyword
  HiLink comaExport	   Keyword
  HiLink comaModuleKeyword  Keyword

  HiLink comaConstructor    Constant

  HiLink comaKeyword	   Keyword
  HiLink comaKeyChar	   Operator
  HiLink comaAnyVar	   Operator
  HiLink comaOperator	   Operator
  HiLink comaSpec	   Identifier

  HiLink comaNumber	   Number
  HiLink comaFloat	   Float
  HiLink comaString	   String
  HiLink comaBoolean	   Boolean

  HiLink comaType	   Type

  HiLink comaTodo	   Todo

  HiLink comaEncl	   Keyword

  delcommand HiLink
endif

let b:current_syntax = "coma"

" vim: ts=8
