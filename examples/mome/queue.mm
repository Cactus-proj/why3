module Seq
  type seq 'a

  abstract 
end

[== Linked list cells =]
type cell 'a =
  | Nil
  | Cons { value: 'a; &next: cell 'a }

[= def @llist (x y: cell 'a) (len: int) -> bool                               =]
[=   variant len                                                              =]
[= : match x with                                                             =]
[=   | Nil => y = Nil && len = 0                                              =]
[=   | Cons { &next } when len > 1 => llist next y (len - 1)                  =]
[=   | Cons { &next } => len = 1 && next = Nil && x == y                      =]

use seq.Seq as Seq

[= Linked list predicate on model =]
def @llist(cells: Seq.seq (cell 'a), len: int) -> bool:
  Seq.length cells = size + 1 && cells[size] = Nil &&
  forall i. 0 <= i < size [= i in 0..size =] ->
    let Cons { &next } = cells[i] in cells[i + 1] = next

[= Queues

       head   +-+--+-+   tail
   +-----------o|sz|o-----------+
   |          +-+--+-+          |
   v                            v
  +-+-+   +-+-+        +-+-+   +-+-+
  |_|o--->|_|o--->...->|_|o--->|_|N|
  +-+-+   +-+-+        +-+-+   +-+-+ =]
type queue 'a = Queue {
  &head: cell 'a;
  &size: int;
  &tail: cell 'a;
  &@cells: Seq.seq (cell 'a);
} [= alias head.next+, tail.next+ =]
  invariant llist cells size
  invariant head == cells[0]
  invariant tail == cells[if size == 0 then size else size - 1]

def @queue_tail_nil(q: queue 'a)
  ensures if q.size = 0 then q.tail = Nil
          else let Cons { &next } = q.tail in next = Nil
: () [= [: ()], [{}] is annoying; syntax for lemmas? =]

def create() -> queue 'a:
  return Queue { head: Nil; size: 0; tail: Nil; }

def size(q: queue 'a) -> int:
  return q.size

def is_empty(q: queue 'a) -> bool:
  return q.size == 0

def clear(q: queue 'a):
  q.size, q.head, q.tail <- 0, Nil, Nil

def push(q: queue 'a, value: 'a):
  let c = Cons { value; next: Nil; } in
  if is_empty(q) then
    q.head, q.tail, q.size <- c, c, 1
  else
    let Cons { &next } = q.tail in
    next, q.tail, q.size <- c, c, q.size + 1

def peek(q: queue 'a) replies 'a | Empty:
  match q.head with
  | Nil            => out Empty
  | Cons { value } => return value

def pop(q: queue 'a) replies 'a | Empty:
  match q.head with
  | Nil => out Empty
  | Cons { value; &next } =>
      q.head, q.size <- next, q.size - 1;
      return value

def transfer_naive(l r: queue 'a):
  while let v = pop(r):
    push(l, v)

def transfer(l r: queue 'a):
  if is_empty(l) then l.head <- r.head else
    let Cons { &next } = l.tail in
    next <- r.head;
  l.size, l.tail <- l.size + r.size, r.tail
