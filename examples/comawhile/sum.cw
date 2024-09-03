use int.Int

let x: int = 1;
while x < 10 invariant { x <= 10 } do
  x = x + 1;
done;

assert {x = 10};
