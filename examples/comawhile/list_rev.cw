use list.List
use list.RevAppend

param l0: list int;
param r0: list int;

let l : list int = l0;
let r : list int = r0;
while l <> Nil
    invariant { rev_append l r = rev_append l0 r0 }
do
    let h, t = l;
    r = Cons h r;
    l = t;
done;

assert { r = rev_append l0 r0 };
