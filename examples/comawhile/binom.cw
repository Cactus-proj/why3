
(** Binomial coefficients

  The binomial coefficient C(n,k) can be computed (unefficiently)
  with a list representing lines of Pascal's triangle.
  https://en.wikipedia.org/wiki/Pascal%27s_triangle

  This program is an example of the syntax of the mini-while langage,
  our first Coma front-end.

  Authors: Paul Patault (Univ Paris-Saclay)
           Jean-Christophe Filliâtre (CNRS)
*)

use int.Int
use list.List
use list.Length
use list.NthNoOpt
use binom.Binom

param n: int;
param k: int;
assume { 0 <= k <= n };

if n=0 || k = 0 then
  assert {comb n k = 1}; halt;
fi;

let ni: int = 1;
let line_cur: list int = Cons 1 Nil;

while ni <= n
  invariant { 1 <= ni = length line_cur }
  invariant { forall i. 0 <= i < ni -> comb (ni-1) i = nth i line_cur }
do
  let ki:int = 0;
  let h:int = 0;
  let line_new:list int = (Nil : list int);

  while line_cur <> Nil
      invariant { 0 <= ki = length line_new <= ni }
      invariant { length line_cur = ni - ki }
      invariant {
        forall i. 0 <= i < ki -> nth i line_new = comb ni (ki-i-1)
      }
      invariant {
        forall i. 0 <= i < ni-ki -> comb (ni-1) (ki+i) = nth i line_cur
      }
      invariant {
        match line_cur with
        | Cons hd _ -> comb ni ki = h + hd
        | _ -> true
        end
      }
  do
    let x, y = line_cur;
    if ni=n /\ ki=k then
      assert { comb n k = h + x };
      halt;
    fi;
    line_new = Cons (h + x) line_new;
    h = x;
    line_cur = y;
    ki = ki+1;
  done;
  line_cur = Cons 1 line_new;
  ni = ni + 1;
done;
