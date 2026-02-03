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

fun accept (r: regexp) (w: word) (n := length w) : bool
  returns mem w r
  replies Cons _ _ => post1 and post2 and ..
        | Nil => dfdf
:= fun a (r: regexp) (i: int) (ck: int -> bool)
    (fun k (j: int) requires i <= j <= n /\ mem w[i..j] r
                    ensures  not ck j)
    requires 0 <= i <= n
    variant n - j
    ensures not cons w r ck i
  := try r with
    [ Empty   => ()
    | Epsilon => k i
    | Char x  => if i < n and w[i] = x then k (i+1)
    | Alt p q => a p i ck k; a q i ck k
    | Star p  => k i; a p i (sub j := i < j && cons w r ck j)
                            (sub j := if i < j then a r j ck k) ] in
  a r 0 (sub j := j = n) (sub j := if j = n then out accept'return true);
  false

fun pigeonhole (n m: int) (f: int -> int) : @int, @int
  requires 0 <= m < n
       and forall i [f i]. 0 <= i < n -> 0 <= f i < m
  replies i1, i2 => 0 <= i1 < i2 < n and f i1 = f i2
        | out not_found => ..
:=
  while 0 <= i < n
    invariant forall k. 0 <= k < i -> f k < m - 1
          and any j . j < k
    variant i with (<), j
  loop {
    if f i = m - 1 then:
      invariant forall k. i < k < j -> f k < m - 1
      while i + 1 <= j < n do -- for j in i + 1 .. n
        if f j = m - 1 then return i,j;
      pigeonhole (n - 1) (m - 1) (sub k := if k < i then f k else f (k + 1))
  }
  pigeonhole n (m - 1) f


