
use int.Int
param p: int;
let x1: int = p;
let x2: int = x1 + x1;
assert { p > 0 -> x2 > p };
halt;
