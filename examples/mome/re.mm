[=
- TODO: named expressions, syntax and priority
- TODO: write effects, global vs per-outcome
- TODO: comprehension terms ?

- TODO: a different syntax for first-order mappings (binder-based or {x => ...}?)

- TODO: admit record shorthand { fld; } -- accept binder flags in patterns? how to qualify?
- TODO: handle properly "@&x", "&&x", "&&&x" in patterns and elsewhere

- should we drop "try ... with ..." and only use "try ... { ... }" (like with loops)?
  I think "try ... with ..." is used ofthen enough just before "}", ")" or "in" to
  not enforce an additional pair of brackets.

- should we forbid one "try with" inside another or always require a "try { }" inside
  branches to avoid ambiguity?

- should we allow omitting semicolons after blocks, like in C?

- should we forbid writing "=> fun_body" after a "replies" clause? This would make
  it look "fun ... replies outcome => postcondition => function_body" which is awful.

- should we accept writing "expects" (and maybe also "requires"?) instead of "invariant"
  in loops?

=]

def accept (r: regexp) (w: word) (n = length w) -> bool
  returns mem w r
  replies Cons _ _ => post1 and post2 and ..
        | Nil => dfdf
: a r 0 ((=) n) (fun j => if j = n then out accept true); false
  where
    a (r: regexp) (i: int) (ck: int -> bool)
      (k: fun (j: int) expects i <= j <= n /\ mem w[i..j] r
                       ensures not ck j)
      expects 0 <= i <= n
      variant n - j
      ensures not cons w r ck i
    { try r with
      | Empty   => ()
      | Epsilon => k i
      | Char x  => if i < n and w[i] = x { k (i+1) }
      | Alt p q => a p i ck k; a q i ck k
      | Star p  => k i; a p i (fun j => i < j && cons w r ck j)
                              (fun j => if i < j then a r j ck k) }

def pigeonhole (n m: int) (f: int -> int) -> (@int, @int)
  expects 0 <= m < n
      and forall i [f i]. 0 <= i < n -> 0 <= f i < m
  replies i1, i2 => 0 <= i1 < i2 < n and f i1 = f i2
        | out not_found => ..
: for i in 0 .. n
    invariant forall k. 0 <= k < i -> f k < m - 1
          and any j . j < k
    variant i -- with (<), j
  { if f i = m - 1 then:
    for j in i+1 .. n
      invariant forall k. i < k < j -> f k < m - 1
    { if f j = m - 1 then return i,j };
    pigeonhole (n - 1) (m - 1) (fun k => if k < i then f k else f (k + 1)) };
  pigeonhole n (m - 1) f

