[=
 Mome Hello World
=]

abstract fun (<=) (x y: int) : bool
abstract fun (>=) (x y: int) : bool
abstract fun (+)  (x y: int) : int
abstract fun (-)  (x y: int) : int

fun fib (n: int) : (r: int)
  requires n >= 0
  variant  n
  ensures  r >= 0
:=
  if n <= 1 then n else fib (n-2) + fib (n-1)
