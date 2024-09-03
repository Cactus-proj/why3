
use int.Int
param p: int;
let x1: int = p;
let x2: int = x1 + x1;
let x3: int = x2 + x2;
let x4: int = x3 + x3;
assert { p > 0 -> x4 > p };
halt;
