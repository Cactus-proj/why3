" Vim syntax file
" Language:     Mome
" Filenames:    *.mm
"
" Adapted from syntax file for Ocaml

" For version 5.x: Clear all syntax items
" For version 6.x: Quit when a syntax file was already loaded
if version < 600
  syntax clear
elseif exists("b:current_syntax") && b:current_syntax == "mome"
  finish
endif

" Mome is case sensitive.
syn case match

" " Script headers highlighted like comments
" syn match    momeComment   "^#!.*"

" lowercase identifier - the standard way to match
syn match    momeLCIdentifier /\<\(\l\|_\)\(\w\|'\)*\>/

syn match    momeKeyChar    "|"

" Errors
syn match    momeBraceErr   "}"
syn match    momeBrackErr   "\]"
syn match    momeParenErr   ")"

syn match    momeCommentErr "=\]"

"syn match    momeThenErr    "\<then\>"
"syn match    momeWithErr    "\<with\>"
syn match    momeModuleErr  "\<module\>"
syn match    momeEndErr     "\<end\>"
"syn match    momeDoErr      "{"

" Some convenient clusters
syn cluster  momeAllErrs contains=momeBraceErr,momeBrackErr,momeParenErr,momeCommentErr,momeDoErr,momeWithErr,momeEndErr,momeDoErr,momeThenErr,momeModuleErr

syn cluster  momeContained contains=momeTodo,momeImport,momeExport,momeModuleContents,momeScopeContents,momeModuleKeyword
" ,momePreDef,momeModParam,momeModParam1,momePreMPRestr,momeMPRestr,momeMPRestr1,momeMPRestr2,momeMPRestr3,momeModRHS,momeFuncWith,momeFuncStruct,momeModTypeRestr,momeModTRWith,momeWith,momeWithRest,momeModType,momeFullMod,momeVal

" Enclosing delimiters
syn region   momeEncl transparent matchgroup=momeKeyChar start="(" matchgroup=momeKeyChar end=")" contains=ALLBUT,@momeContained,momeParenErr
syn region   momeEncl transparent matchgroup=momeKeyChar start="{" matchgroup=momeKeyChar end="}"  contains=ALLBUT,@momeContained,momeBraceErr
syn region   momeEncl transparent matchgroup=momeKeyChar start="\[" matchgroup=momeKeyChar end="\]" contains=ALLBUT,@momeContained,momeBrackErr

" Comments
syn region   momeComment matchgroup=momeCommentToken start="\[=" matchgroup=momeCommentToken end="=\]" contains=momeComment,momeTodo
syn region   momeLineComment matchgroup=momeCommentToken start="--" end="\n" contains=momeTodo

syn keyword  momeTodo contained TODO FIXME XXX NOTE ERROR FAIL NEW

" Blocks
"syn region   momeNone matchgroup=momeKeyword start="\<\(try\|match\)\>" matchgroup=momeKeyword end="\<with\>\|{" contains=ALLBUT,@momeContained,momeWithErr
"syn region   momeNone matchgroup=momeKeyword start="\<if\>" matchgroup=momeKeyword end="\<then\>\|{" contains=ALLBUT,@momeContained,momeThenErr
"syn region   momeNone matchgroup=momeKeyword start="\<\(while\|for\)\>" matchgroup=momeKeyword end="{" contains=ALLBUT,@momeContained,momeDoErr

syn region   momeNone matchgroup=momeKeyword start="\<out\>" matchgroup=momeConstructor end="\<\(\l\|\u\)\(\w\|'\)*\>" contains=@momeAllErrs,momeComment

" Modules

syn region   momeModule matchgroup=momeKeyword start="\<module\>" matchgroup=momeModSpec end="\<\u\(\w\|'\)*\>" contains=@momeAllErrs,momeComment skipwhite skipempty nextgroup=momeModuleContents
syn region   momeScope matchgroup=momeKeyword start="\<scope\>" matchgroup=momeModSpec end="\<\u\(\w\|'\)*\>" contains=@momeAllErrs,momeComment,momeImport skipwhite skipempty nextgroup=momeModuleContents

syn region   momeModuleContents start="" matchgroup=momeModSpec end="\<end\>" contained contains=ALLBUT,@momeContained,momeEndErr,momeModule

syn region   momeNone matchgroup=momeKeyword start="\<\(use\|clone\)\>" matchgroup=momeModSpec end="\<\(\w\+\.\)*\u\(\w\|'\)*\>" contains=@momeAllErrs,momeComment,momeString,momeImport,momeExport
syn keyword  momeExport contained export
syn keyword  momeImport contained import

syn region   momeNone matchgroup=momeKeyword start="\<import\>" matchgroup=momeModSpec end="\<\(\u\(\w\|'\)*\.\)*\u\(\w\|'\)*\>" contains=@momeAllErrs,momeComment

syn region   momeNone matchgroup=momeKeyword start="\<\(axiom\|lemma\|goal\)\>" matchgroup=momeNone end="\<\w\(\w\|'\)\>\|" contains=@momeAllErrs,momeComment

syn keyword  momeKeyword  and any as assert assume break by
syn keyword  momeKeyword  coinductive continue def
syn keyword  momeKeyword  else exists for forall fun
syn keyword  momeKeyword  if in inductive let label
syn keyword  momeKeyword  match meta not
syn keyword  momeKeyword  partial predicate
syn keyword  momeKeyword  rec return so then try type
syn keyword  momeKeyword  val when where while with

syn keyword  momeBoolean  true false

syn keyword  momeType     bool float int list map option real range
syn keyword  momeType     array ref unit

syn keyword  momeSpec     absurd alias decides diverges ensures expects ghost
syn keyword  momeSpec     invariant reads replies requires returns variant writes
syn keyword  momeSpec     at old

syn match    momeConstructor  "(\s*)"
syn match    momeConstructor  "\u\(\w\|'\)*\>"
syn match    momeModPath      "\u\(\w\|'\)*\."he=e-1

syn region   momeString       start=+"+ skip=+\\\\\|\\"+ end=+"+

syn match    momeType         "&"
syn match    momeType         "@"

syn match    momeOperator     "\.\.=\?"
syn match    momeOperator     "[-=]\.\."
syn match    momeOperator     "=>"
syn match    momeOperator     "->"
syn match    momeOperator     "<->\?"
syn match    momeOperator     "/\\"
syn match    momeOperator     "\\/"
syn match    momeOperator     "&&"
syn match    momeOperator     "<>"
syn match    momeKeyChar      "|"
syn match    momeKeyChar      ";"
" FIXME? is this too inefficient?
syn match    momeOperator     "[^<>~=:+*/%$&@^.|#!?]=[^<>~=:+*/%$&@^.|#!?]"ms=s+1,me=e-1
syn match    momeOperator                         "^=[^<>~=:+*/%$&@^.|#!?]"me=e-1
syn match    momeOperator     "[^<>~=:+*/%$&@^.|#!?]=$"ms=s+1

syn match    momeAnyVar       "\<_\>"

syn match    momeNumber       "\<-\=\d\(_\|\d\)*\>"
syn match    momeNumber       "\<-\=0[x|X]\(\x\|_\)\+\>"
syn match    momeNumber       "\<-\=0[o|O]\(\o\|_\)\+\>"
syn match    momeNumber       "\<-\=0[b|B]\([01]\|_\)\+\>"
syn match    momeFloat        "\<-\=\d\+[eE][-+]\=\d\+\>"
syn match    momeFloat        "\<-\=\d\+\.\d*\([eE][-+]\=\d\+\)\=\>"
syn match    momeFloat        "\<-\=0[x|X]\x\+\.\?\x*[pP][-+]\=\d\+\>"

" Synchronization
syn sync minlines=50
syn sync maxlines=500

syn sync match momeModuleSync  grouphere  momeModule  "\<module\>"
syn sync match momeModuleSync  groupthere momeModule  "\<end\>"

syn sync match momeScopeSync   grouphere  momeScope   "\<scope\>"
syn sync match momeScopeSync   groupthere momeScope   "\<end\>"

" Define the default highlighting.
" For version 5.7 and earlier: only when not done already
" For version 5.8 and later: only when an item doesn't have highlighting yet
if version >= 508 || !exists("did_mome_syntax_inits")
  if version < 508
    let did_mome_syntax_inits = 1
    command -nargs=+ HiLink hi link <args>
  else
    command -nargs=+ HiLink hi def link <args>
  endif

  HiLink momeBraceErr	   Error
  HiLink momeBrackErr	   Error
  HiLink momeParenErr	   Error
  HiLink momeCommentErr    Error
  HiLink momeEndErr	   Error
  HiLink momeThenErr	   Error
  HiLink momeWithErr	   Error
  HiLink momeDoErr	   Error
  HiLink momeModuleErr	   Error

  HiLink momeComment	   Comment
  HiLink momeLineComment   Comment
  HiLink momeCommentToken  CommentAlt

  HiLink momeModPath	   Include
  HiLink momeModSpec	   Include
  HiLink momeImport	   Keyword
  HiLink momeExport	   Keyword
  HiLink momeModuleKeyword Keyword

  HiLink momeConstructor    Constant

  HiLink momeKeyword	   Keyword
  HiLink momeKeyChar	   Operator
  HiLink momeAnyVar	   Operator
  HiLink momeOperator	   Operator
  HiLink momeSpec	   Identifier

  HiLink momeNumber	   Number
  HiLink momeFloat	   Float
  HiLink momeString	   String
  HiLink momeBoolean	   Boolean

  HiLink momeType	   Type

  HiLink momeTodo	   Todo

  HiLink momeEncl	   Keyword

  delcommand HiLink
endif

let b:current_syntax = "mome"

" vim: ts=8
