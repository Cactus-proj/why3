[=
- TODO: named expressions, syntax and priority
- TODO: write effects, global vs per-outcome
- TODO: loop invariants inside loop body?
- TODO: assignments, parallel assignments
- TODO: for-loops, foreach-loops, comprehension terms
- TODO: conditions in curly braces?

- TODO: a different syntax for first-order mappings (binder-based or {x => ...}?)
- TODO: admit ": ret-type | out name param-types ..."? what about functional results?
- TODO: admit "replies []" and ": 0" for never-returning functions?
- TODO: nullary functions executed in-place

=]

def accept (r: regexp) (w: word) (n = length w) -> bool
  returns mem w r
  replies Cons _ _ => post1 and post2 and ..
        | Nil => dfdf
: a r 0 (fun j => j = n) (fun j => if j = n { out accept'return true });
  false
where
  a (r: regexp) (i: int) (ck: int -> bool)
    (k: fun (j: int) expects i <= j <= n /\ mem w[=i..j=] r
                     ensures not ck j)
    expects 0 <= i <= n
    variant n - j
    ensures not cons w r ck i
  : try r
    { Empty   => ()
    | Epsilon => k i
    | Char x  => if i < n and w[=i=] = x then k (i+1)
    | Alt p q => a p i ck k; a q i ck k
    | Star p  => k i; a p i (fun j => i < j && cons w r ck j)
                            (fun j => if i < j { a r j ck k }) }

def pigeonhole (n m: int) (f: int -> int) -> @int, @int
  expects 0 <= m < n
      and forall i [f i]. 0 <= i < n -> 0 <= f i < m
  replies i1, i2 => 0 <= i1 < i2 < n and f i1 = f i2
        | out not_found => ..
{ while 0 <= i < n
    invariant forall k. 0 <= k < i -> f k < m - 1
          and any j . j < k
    variant i -- with (<), j
  { if f i = m - 1 then:
      while i + 1 <= j < n -- for j in i + 1 .. n
        invariant forall k. i < k < j -> f k < m - 1
      do if f j = m - 1 { return i,j };
      pigeonhole (n - 1) (m - 1) (fun k => if k < i then f k else f (k + 1)) };
  pigeonhole n (m - 1) f
}


