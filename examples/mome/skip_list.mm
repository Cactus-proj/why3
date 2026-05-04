module Array

  type t 'a = array 'a [= `['a]`? =]

  val size (a: t 'a) -> int

  val create (i: int) -> (a: t 'a)
    expects 0 <= i
    ensures size a = i

  val get (a: t 'a) (i: int) -> 'a
    expects 0 <= i < size a

  def ([]) (a: t 'a) (i: int) -> 'a
    expects 0 <= i < size a
  : get a i

  val set (a: t 'a) (i: int) (x: 'a) -> ()
    expects 0 <= i < size a
    ensures forall j. 0 <= j < size && i <> j -> a[j] = old a[j]

  def ([<-]) (a : t 'a) (i: int) (x: 'a)
    expects 0 <= i < size a
  : set a i x

end

module Random

  val float (p: float) -> (r: float)
    ensures 0.0 <= r <= p

end

[== Skip Lists.

    William Pugh
    Skip Lists: A Probabilistic Alternative to Balanced Trees
    Communications of the ACM, Volume 33, Issue 6, 1990
    https://doi.org/10.1145/78973.78977

=]
module SkipList

  [= FIXME: type variable with `Ord` typeclass constraint =]
  type elt
  val cmp (l r: elt) -> int

  use Array [= `open Array` =]

  type node = Empty | Node {
    elem: elt;
    next: array node;  [= `[node]`? =]
  }

  type t = SL {
     prob: float;
     maxl: int;
    &init: int;
     head: array node; [= `[node]`? =]
    &size: int;
  } invariant 0 <= init <= maxl
    invariant forall i. init < i <= maxl -> head[i] = Empty
    invariant if size = 0 then init = 0 && head[0] = Empty
              else head[init] != Empty
  [= TODO:
     ```ocaml
     let rec check sz prev n =
       if n == null then
         assert (sz = s.size)
       else (
         (match prev with
          | None -> () | Some x -> assert (X.compare x n.elt < 0));
         assert (Array.length n.next <= s.init + 1);
         check (sz + 1) (Some n.elt) n.next.(0)
       ) in
     check 0 None s.head.(0)
     ``` =]

  def create (prob: float) (maxl: int) -> t | out InvalidArg string:
    [= FIXME: `|| maxl + 1 >= Sys.max_array_length` =]
    if prob <= 0. || prob >= 1. || maxl < 0 then reply InvalidArg "create";
    let head = Array.create (maxl + 1) null in
    SL { prob: prob; maxl: maxl; init: 0; head: head; size: 0; }

  def size (s: t) -> int:
    s.size

  def mem (s: t) (x: elt) -> bool:
    ask find s.init s.head with out Found => true
    where find (lvl: int) (a: node) -> bool | out Found:
        ask a[lvl] with
        | Empty => down lvl a
        | Node { elem: elem; next: next; } =>
            let c = cmp x elem in
            if c == 0 then reply Found
            else if c > 0 then find lvl next
            else down lvl a
      and down (lvl: int) (a: array node) -> bool | out Found:
        lvl > 0 && find (lvl - 1) a

  def min_elt (s: t) -> elt:
    s.head[0].elem

  use Random as Rnd

  def random_level (maxl: int) (prob: float) -> (lvl: int)
    expects maxl >= 0
    expects 0.0 <= prob <= 1.0
    ensures 0 <= lvl <= maxl
  : loop 0
    where loop (lvl: int) -> (r: int)
      expects lvl <= maxl
      ensures lvl <= r <= maxl
      variant maxl - lvl
    : if lvl == maxl || Rnd.float 1.0 < prob then lvl
      else loop << lvl + 1

  def add (s: t) (x: elt):
    ask find s.init s.head with Found => () | () =>
      let l = random_level s.maxl s.prob in
      let n = Node { elt: x; next: Array.create (l + 1) null; } in
      s.init <- max s.init l;
      for i in 0..=l { n.next[i] <- upd[i][i]; upd[i][i] <- n };
      s.size <- s.size + 1
    where upd = Array.create (s.maxl + 1) s.head
      and find (lvl: int) (a: array node) -> () | out Found:
        ask a[lvl] with
        | Empty => down lvl a
        | Node { elem: elem; next: next; } =>
            let c = cmp x elem in
            if c = 0 then reply Found
            else if c > 0 then find lvl n.next
            else down lvl a
      and down (lvl: int) (a: array node) -> () | out Found:
        upd[lvl] <- a;
        if lvl > 0 then find (lvl - 1) a

  def remove (s: t) (x: elt):
    ask
      ask find s.init s.head with
      | Empty | Node { elem: elem; } when cmp elem x != 0 => reply NotFound
      | n => n
    with out NotFound => () | Node { next: next; } =>
      next >> Array.iteri << fun i p { upd[i][i] <- p }; s.size <- s.size - 1;
      while s.init > 0 and any Empty = s.head[s.init] { s.init <- s.init - 1 }
    where upd = Array.create (s.init + 1) s.head
      and find (lvl: int) (a: array node) -> node | out NotFound:
        ask a[lvl] with
        | Empty => if lvl == 0 then reply NotFound else find (lvl - 1) a
        | Node { elem: e; next: next; } as n =>
            if cmp x e > 0 then find lvl next else:
            upd[lvl] <- a; if lvl = 0 then n else find (lvl - 1) a

  def iter (f: elt -> ()) (s: t):
    [= let &n = ref s.head[0] in
       while any Node { elem; next; } = !n:
         f elem; n := next[0] =]
    loop s.head[0] where
      loop (n: node):
        ask n with Empty => () | Node { elem: e; next: n; } => f e; loop n[0]
    [= loop s.head[0] where
         loop Empty: ()
         loop (Node { elem; next; }): f elem; loop next[0] =]

end
