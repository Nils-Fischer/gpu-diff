import Base
import ./types.bend as Xd
import ./spec-copy.bend as Spec

def nat_eq_sym(+a: Nat, +b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      nat_eq_sym(ap, bp)

def same_ids_sym(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> {Spec.same_ids(xs, ys) == Spec.same_ids(ys, xs) : Bool}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} y <> yt:
      {==}
    case x <> xt Nil{}:
      {==}
    case x <> xt y <> yt:
      %nat_eq_sym(x, y) : {Nat.is_eq(x, y) && Spec.same_ids(xt, yt) == _ && Spec.same_ids(yt, xt) : Bool}
      %same_ids_sym(xt, yt) : {Nat.is_eq(x, y) && Spec.same_ids(xt, yt) == Nat.is_eq(x, y) && _ : Bool}
      {==}

def swap_and(+x: Bool, +y: Bool, +z: Bool) -> {x && y && z == y && x && z : Bool}:
  match x y:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def marks_sym(+a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>,
  +ma: List<&2, Bool>, +mb: List<&2, Bool>) ->
  {Spec.marks_ok(Xd.Marks{ma, mb}, a, b) == Spec.marks_ok(Xd.Marks{mb, ma}, b, a) : Bool}:
  %same_ids_sym(Spec.unmarked(a, ma), Spec.unmarked(b, mb)) :
    {Spec.marks_ok(Xd.Marks{ma, mb}, a, b) == Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b)) && Nat.is_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a)) && _ : Bool}
  swap_and(Nat.is_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a)),
    Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b)),
    Spec.same_ids(Spec.unmarked(a, ma), Spec.unmarked(b, mb)))

def use_sym(+a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +ma: List<&2, Bool>, +mb: List<&2, Bool>,
  valid: {Spec.marks_ok(Xd.Marks{ma, mb}, a, b) == True{} : Bool}) ->
  {Spec.marks_ok(Xd.Marks{mb, ma}, b, a) == True{} : Bool}:
  %marks_sym(a, b, ma, mb) : {_ == True{} : Bool}
  valid

def duplicate(-A: Type, -x: A, -y: A, e: {x == y : A}) -> {x == y : A} & {x == y : A}:
  %e : {x == _ : A} & {x == _ : A}
  ({==}, {==})
