import Base
import ./main.bend as Xd
import ./review-api.bend as Api

def same_ids(xs: List<&2, Nat>, ys: List<&2, Nat>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case x <> xt y <> yt:
      Nat.is_eq(x, y) && same_ids(xt, yt)
    case _ _:
      False{}

def unmarked(xs: List<&2, Xd.Rec>, mask: List<&2, Bool>) -> List<&2, Nat>:
  match xs mask:
    case Xd.Rec{id, _} <> xs False{} <> rest:
      id <> unmarked(xs, rest)
    case _ <> xs True{} <> rest:
      unmarked(xs, rest)
    case _ _:
      Nil{}

def marks_ok(marks: Api.Marks, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>) -> Bool:
  match marks:
    case Api.Marks{+ma, +mb}:
      Nat.is_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a))
        && Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b))
        && same_ids(unmarked(a, ma), unmarked(b, mb))

def changed(mask: List<&2, Bool>) -> Nat:
  match mask:
    case Nil{}:
      0n
    case True{} <> t:
      1n+changed(t)
    case False{} <> t:
      changed(t)

def counts(marks: Api.Marks) -> Nat & Nat:
  match marks:
    case Api.Marks{a, b}:
      (changed(a), changed(b))

def complete(run: Api.Run) -> Bool:
  match run:
    case Api.Run{_, done}:
      done

def result(run: Api.Run) -> Api.Marks:
  match run:
    case Api.Run{marks, _}:
      marks

def pick(side: Bool, a: Nat, b: Nat) -> Nat:
  match side:
    case True{}:
      a
    case False{}:
      b

def covered(s: List<&2, Xd.Hunk>, +i: Nat, +side: Bool) -> Bool:
  match s:
    case Nil{}:
      False{}
    case Xd.Hunk{i1, i2, c1, c2} <> t:
      +start = pick(side, i1, i2)
      count = pick(side, c1, c2)
      (Nat.is_le(start, i) && Nat.is_lt(i, Nat.add(start, count))) || covered(t, i, side)

def mask_go(n: Nat, +i: Nat, +s: List<&2, Xd.Hunk>, +side: Bool) -> List<&2, Bool>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      covered(s, i, side) <> mask_go(p, 1n+i, s, side)

def script_marks(+s: List<&2, Xd.Hunk>, n1: Nat, n2: Nat) -> Api.Marks:
  Api.Marks{mask_go(n1, 0n, s, True{}), mask_go(n2, 0n, s, False{})}

def second(marks: Api.Marks) -> List<&2, Bool>:
  match marks:
    case Api.Marks{_, b}:
      b
