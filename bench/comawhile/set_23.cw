
use int.Int
param p: int;
let x1: int = p;
let x2: int = x1 + x1;
let x3: int = x2 + x2;
let x4: int = x3 + x3;
let x5: int = x4 + x4;
let x6: int = x5 + x5;
let x7: int = x6 + x6;
let x8: int = x7 + x7;
let x9: int = x8 + x8;
let x10: int = x9 + x9;
let x11: int = x10 + x10;
let x12: int = x11 + x11;
let x13: int = x12 + x12;
let x14: int = x13 + x13;
let x15: int = x14 + x14;
let x16: int = x15 + x15;
let x17: int = x16 + x16;
let x18: int = x17 + x17;
let x19: int = x18 + x18;
let x20: int = x19 + x19;
let x21: int = x20 + x20;
let x22: int = x21 + x21;
let x23: int = x22 + x22;
assert { p > 0 -> x23 > p };
halt;
