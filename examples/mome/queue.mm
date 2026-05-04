
module Int

  [= FIXME: typeclass instance =]
  val (==) (x y: int) -> (res: bool)
    ensures res <-> x = y

  [= FIXME: syntax error on `val (-_) (x: int) -> int` =]
  val (+) (x y: int) -> int
  val (*) (x y: int) -> int

  def (-) (x y: int): x + -y

  [= FIXME: typeclass instance =]
  val (<) (x y: int) -> bool
  def (>) (x y: int): y < x
  def (<=) (x y: int): x < y || x == y
  def (>=) (x y: int): y <= x

end

module Seq

  use Int

  [== Polymorphic sequences ==]
  type t 'a

  val ghost length (s: t 'a) -> (len: int)
    ensures len >= 0

  val ghost get (s: t 'a) (i: int) -> 'a
    expects 0 <= i <= length s

  [= FIXME: typeclass instance =]
  def ghost ([]) (s: t 'a) (i: int) -> 'a:
    get s i

  val ghost init (len: int) (f: int -> 'a) -> (res: t 'a)
    expects 0 <= len
    ensures length res = len
    ensures forall i. 0 <= i < len -> res[i] = f i

  def ghost singleton (v: 'a) -> (res: t 'a)
    ensures length res = 1
    ensures res[0] = v
  : init 1 << fun _: v

  [= FIXME: typeclass instance =]
  val ghost (==) (s1 s2: t 'a) -> (res: bool)
    ensures res <-> length s1 = length s2 &&
                    forall i. 0 <= i < length s1 -> s1[i] = s2[i]
    ensures res -> s1 = s2 [= FIXME: relation between `=` and `==`? =]

  def ghost set (s: t 'a) (i: int) (v: 'a) -> (res: t 'a)
    expects 0 <= i < length s
    ensures length res = length s
    ensures res[i] = v
    ensures forall j. 0 <= j < length s && j <> i -> res[j] = s[j]
  : init (length s) << fun j: if j = i then v else s[j]

  [= FIXME: typeclass instance =]
  def ghost ([<-]) (s: t 'a) (i: int) (v: 'a) -> t 'a:
    set s i v
end

module Queue

  [== Linked list cells ==]
  type cell 'a =
    | Nil
    | Cons { value: 'a; &next: cell 'a; }

  [= def ghost llist (x y: cell 'a) (len: int) -> bool                        =]
  [=   variant len                                                            =]
  [= : try x with                                                             =]
  [=   | Nil => y = Nil && len = 0                                            =]
  [=   | Cons { &next } when len > 1 => llist next y (len - 1)                =]
  [=   | Cons { &next } => len = 1 && next = Nil && x == y                    =]

  [= FIXME: modules not opened by default? `use` vs `open`? =]
  use Int        [= `open Int`? =]
  use Seq as Seq [= `use Seq`?  =]

  [== FIXME: automatic typeclass instance ==]
  def (==) (l r: cell 'a) -> (res: bool)
    [= `ensures res <-> l = r` Not necessarily, depends on `(==)` for `'a` =]
  : ask l, r with
    | Nil, Nil => true
    | Cons _, Cons _ => l.value == r.value && l.next == r.next
    | Nil, Cons _ | Cons _, Nil => false

  [= Linked list predicate on model =]
  def ghost llist (cells: Seq.t (cell 'a)) (len: int) -> bool:
    Seq.length cells = len + 1 && cells[len] = Nil &&
    forall i. 0 <= i < len -> cells[i + 1] = cells[i].next

  [= Queues

         head   +-+--+-+   tail
     +-----------o|sz|o-----------+
     |          +-+--+-+          |
     v                            v
    +-+-+   +-+-+        +-+-+   +-+-+
    |_|o--->|_|o--->...->|_|o--->|_|N|
    +-+-+   +-+-+        +-+-+   +-+-+ =]

  type queue 'a = Queue { &head:  cell 'a;
                          &size:  int;
                          &tail:  cell 'a;
                    ghost &cells: Seq.t (cell 'a);
  } [= alias head.next+, tail.next+ =]
    invariant llist cells size
    invariant head = cells[0]
    invariant tail = cells[if size = 0 then size else size - 1]

  def ghost queue_tail_nil (q: queue 'a)
    ensures Nil = if q.size = 0 then q.tail else q.tail.next
  : () [= `: ()`, `{}` is annoying; syntax for lemmas? =]

  def create () -> queue 'a:
    Queue { head: Nil; size: 0; tail: Nil; cells: Seq.singleton Nil }

  def size (q: queue 'a) -> int:
    q.size

  def is_empty (q: queue 'a) -> bool:
    q.size == 0

  def clear (q: queue 'a):
    q.size, q.head, q.tail, q.cells <- 0, Nil, Nil, Seq.singleton Nil

  def push (q: queue 'a, value: 'a):
    let c = Cons { value: value; next: Nil; } in
    if is_empty q then
      q.head, q.tail, q.size, q.cells <- c, c, 1,
        Seq.create 2 << fun i: if i == 0 then c else Nil
    else
      q.tail.next, q.tail, q.size, q.cells <- c, c, q.size + 1,
        Seq.create (q.size + 2) << fun i:
          if i < q.size then q.cells[i] else if i == q.size then c else Nil

  def peek (q: queue 'a) -> 'a | out Empty
    replies v         => q.head.value = v
          | out Empty => is_empty q
  : ask q.head with
    | Nil                   => out Empty
    | Cons { value: value } => value

  def pop (q: queue 'a) -> 'a | out Empty:
    ask q.head with
    | Nil => out Empty
    | Cons { value: value; next: &next } =>
        q.head, q.size, q.cells <-
          next, q.size - 1, Seq.create q.size << fun i: q.cells[i + 1];
        if q.size == 0 then q.tail <- Nil;
        value

  def transfer (l r: queue 'a):
    (if is_empty(l) then l.head else l.tail.next) <- r.head;
    l.size, l.tail <- l.size + r.size, r.tail;
    r.head, r.size, r.tail <- Nil, 0, Nil

end
