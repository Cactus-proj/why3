[=
 Mome Hello World
=]

val (<=) (x y: int) -> bool
val (>=) (x y: int) -> bool
val (+)  (x y: int) -> int
val (-)  (x y: int) -> int

def fib (n: int) -> (r: int)
  expects { n >= 0 }
  variant n
  ensures r >= 0
: if n <= 1 then n else fib (n-2) + fib (n-1)
