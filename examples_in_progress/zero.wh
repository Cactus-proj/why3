use int.Int
use list.List
use coma.Binom

param n: int;
param k: int;

assume { 0 <= k <= n };

if (n=0) then assert {comb n k = 1}; halt;
else;

let ni: int = 1;
let line_cur: list int = Cons 1 Nil;

while ni <= n
  invariant {forall hd. forall tl. line_cur = Cons hd tl -> hd = 1}
  invariant {exists tl. line_cur = Cons 1 tl}
do
  let ki:int = 0;
  let h:int  = 0;
  let line_new:list int = (Nil : list int);

  while line_cur <> Nil
      invariant { forall hd. forall tl. line_cur = Cons hd tl ->
        comb ni ki = h + hd
      }
      (* invariant { forall hd. forall tl. line_new = Cons hd tl ->
      } *)
  do
    let x, y = line_cur;
    if (ni=n /\ ki=k) then
      assert { comb n k = h + x };
      halt;
    else;
    line_new = Cons (h + x) line_new;
    assert {comb n k = h + x};
    h = x;
    line_cur = y;
    ki = ki+1;
  done;
  line_cur = Cons 1 line_new;
  ni = ni + 1;
done;


  (*
  let x: int = 1;
  while (x < 10) invariant x <= 10 do
    x = x + 1 ;
  done ;
  assert {x = 10};
    *)
