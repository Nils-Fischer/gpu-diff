# Specification helpers for LAWS.bend, not part of the program.
# Keep this file and LAWS.bend unchanged when rewriting main.bend or
# PROOF.bend.

import Base
import ./main.bend as Xd

# the line ids of a file, in order
def ids(xs: List<&2, Xd.Rec>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Xd.Rec{i, _} <> t:
      i <> ids(t)

# the number of lines that a script changes, in both files
def cost(s: List<&2, Xd.Hunk>) -> Nat:
  match s:
    case Nil{}:
      0n
    case Xd.Hunk{_, _, c1, c2} <> t:
      Nat.add(Nat.add(c1, c2), cost(t))

# apply(s, at1, a, at2, b): rewrite a with script s. a is file 1 from
# line at1 and b is file 2 from line at2. Each hunk copies the lines of
# a above it, drops its chg1 lines of a, and takes its chg2 lines of b.
def apply(s: List<&2, Xd.Hunk>, +at1: Nat, +a: List<&2, Nat>,
  +at2: Nat, +b: List<&2, Nat>) -> List<&2, Nat>:
  match s:
    case Nil{}:
      a
    case Xd.Hunk{+i1, +i2, +c1, +c2} <> t:
      +gap1 = Nat.sub(i1, at1)
      +gap2 = Nat.sub(i2, at2)
      +new = List.take(&2, Nat, List.drop(&2, Nat, b, gap2), c2)
      +rest = apply(t, Nat.add(i1, c1), List.drop(&2, Nat, a, Nat.add(gap1, c1)),
        Nat.add(i2, c2), List.drop(&2, Nat, b, Nat.add(gap2, c2)))
      List.append(&2, Nat, List.take(&2, Nat, a, gap1), List.append(&2, Nat, new, rest))

# wf(s, first, at1, at2, n1, n2): the hunks of s are a real edit script
# of files with n1 and n2 lines. Hunks are in order, inside the files,
# not empty, and aligned: the same count of unchanged lines comes
# before each hunk in both files. One or more unchanged lines separate
# two hunks, so no hunk can merge with the next.
def wf(s: List<&2, Xd.Hunk>, first: Bool, +at1: Nat, +at2: Nat, +n1: Nat, +n2: Nat) -> Bool:
  match s:
    case Nil{}:
      Nat.is_le(at1, n1) && Nat.is_le(at2, n2) && Nat.is_eq(Nat.sub(n1, at1), Nat.sub(n2, at2))
    case Xd.Hunk{+i1, +i2, +c1, +c2} <> t:
      Nat.is_le(at1, i1) && Nat.is_le(at2, i2)
        && Nat.is_eq(Nat.sub(i1, at1), Nat.sub(i2, at2))
        && (first || Nat.is_lt(at1, i1))
        && Nat.is_le(1n, Nat.add(c1, c2))
        && wf(t, False{}, Nat.add(i1, c1), Nat.add(i2, c2), n1, n2)

# s is a real edit script that turns a into b
def Valid(s: List<&2, Xd.Hunk>, a: List<&2, Xd.Rec>, b: List<&2, Xd.Rec>) -> Type:
  {wf(s, True{}, 0n, 0n, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == True{} : Bool}
    & {apply(s, 0n, ids(a), 0n, ids(b)) == ids(b) : List<&2, Nat>}

# the fields of a compare result
def ran_out(run: Xd.Run) -> Bool:
  match run:
    case Xd.Run{_, out, _}:
      out

def marks_of(run: Xd.Run) -> Xd.Marks:
  match run:
    case Xd.Run{marks, _, _}:
      marks

# element-wise equality of two id lists
def same_ids(xs: List<&2, Nat>, ys: List<&2, Nat>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case x <> xt y <> yt:
      Nat.is_eq(x, y) && same_ids(xt, yt)
    case _ _:
      False{}

# the ids of the lines that a mask leaves unchanged
def unmarked(xs: List<&2, Xd.Rec>, mask: List<&2, Bool>) -> List<&2, Nat>:
  match xs mask:
    case Xd.Rec{id, _} <> xs False{} <> rest:
      id <> unmarked(xs, rest)
    case _ <> xs True{} <> rest:
      unmarked(xs, rest)
    case _ _:
      Nil{}

# one flag per line in both files, and the same unchanged lines in both
def marks_ok(marks: Xd.Marks, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>) -> Bool:
  match marks:
    case Xd.Marks{+ma, +mb}:
      Nat.is_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a))
        && Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b))
        && same_ids(unmarked(a, ma), unmarked(b, mb))

# the number of changed lines in a mask
def changed(mask: List<&2, Bool>) -> Nat:
  match mask:
    case Nil{}:
      0n
    case True{} <> t:
      1n+changed(t)
    case False{} <> t:
      changed(t)

def pick(side: Bool, a: Nat, b: Nat) -> Nat:
  match side:
    case True{}:
      a
    case False{}:
      b

# is line i of one file inside a hunk of s? side True is file 1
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

# the flags that a script of files with n1 and n2 lines stands for
def script_marks(+s: List<&2, Xd.Hunk>, n1: Nat, n2: Nat) -> Xd.Marks:
  Xd.Marks{mask_go(n1, 0n, s, True{}), mask_go(n2, 0n, s, False{})}

# git's isspace: tab, line feed, carriage return, space
def is_space(+c: U32) -> Bool:
  U32.is_eq(c, 9) || U32.is_eq(c, 10) || U32.is_eq(c, 13) || U32.is_eq(c, 32)

# line feed or carriage return: whitespace that adds no column
def is_line_end(+c: U32) -> Bool:
  U32.is_eq(c, 10) || U32.is_eq(c, 13)

# n space bytes
def spaces(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      32 <> spaces(p)

# the column after a tab at column k
def tab_stop(+k: Nat) -> Nat:
  Nat.add(k, Nat.sub(8n, (k % 8n : Nat)))

# the indent of a line of only spaces: below the clamp it is blank
def blank_or_cap(below: Bool) -> Xd.Indent:
  match below:
    case True{}:
      Xd.Blank{}
    case False{}:
      Xd.Col{200n}
