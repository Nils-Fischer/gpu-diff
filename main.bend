# xdiff: a port of git's xdiff/xdiffi.c (Myers diff, change compaction,
# and the edit script) to pure Bend. LAWS.bend states what diff must do.
#
# Input file: whitespace-separated numbers. First the case count, then
# per case: need_min indent n (id ind)*n m (id ind)*m. ind 0 is a blank
# line and c+1 is column c. Output per case: count ran_out bad_split,
# then one "i1 i2 chg1 chg2" line per hunk.
#
#   bend main.bend -o xdiff && ./xdiff +RTS --threads 1 --gpu off -RTS cases.txt

import Base

# xpparam_t.flags, reduced to the two bits that xdiffi.c reads
type Flags is Data:
  Flags{need_min: Bool, indent: Bool}

# the result of get_indent: -1 in C is Blank{}
type Indent is Data:
  Blank{}
  Col{n: Nat}

# one line of a prepared file: minimal_perfect_hash and get_indent
type Rec is Data:
  Rec{id: Nat, indent: Indent}

# xdchange_t: at line i1 of file 1 and line i2 of file 2, chg1 lines
# of file 1 are replaced by chg2 lines of file 2
type Hunk is Data:
  Hunk{i1: Nat, i2: Nat, chg1: Nat, chg2: Nat}

# the changed flags of both files: xdfile_t.changed
type Marks is Data:
  Marks{a: List<&2, Bool>, b: List<&2, Bool>}

# the result of xdl_recs_cmp. ran_out: after trimming and handling
# empty sides, a box needed a split but had zero fuel.
# bad_split: xdl_split returned a point outside the trimmed box, or
# either diagonal corner: (off1, off2) or (lim1, lim2).
# Off-diagonal corners are valid. Either failure marks the residual
# box changed, so the marks stay aligned.
type Run is Data:
  Run{marks: Marks, ran_out: Bool, bad_split: Bool}

# Small helpers
# -------------

def nat_pick(c: Bool, a: Nat, b: Nat) -> Nat:
  match c:
    case True{}:
      a
    case False{}:
      b

def bool_pick(c: Bool, a: Bool, b: Bool) -> Bool:
  match c:
    case True{}:
      a
    case False{}:
      b

# n copies of flag before acc
def repeat(n: Nat, +flag: Bool, acc: List<&2, Bool>) -> List<&2, Bool>:
  match n:
    case 0n:
      acc
    case 1n+p:
      repeat(p, flag, flag <> acc)

# Read-only line tables
# ---------------------
# A perfect binary tree: a lane borrows it, so reads need no counts.

type Tree is Data:
  TLeaf{v: Nat}
  TNode{l: Tree, r: Tree}

def tree_get.go(t: Tree, +h: Nat, +i: Nat, z: Bool) -> Nat:
  match t z:
    case TLeaf{v} _:
      v
    case TNode{l, _} True{}:
      +h2 = Nat.div(h, 2n)
      tree_get.go(l, h2, i, Nat.is_lt(i, h2))
    case TNode{_, r} False{}:
      +h2 = Nat.div(h, 2n)
      +j = Nat.sub(i, h)
      tree_get.go(r, h2, j, Nat.is_lt(j, h2))

def tree_get(t: Tree, +h: Nat, +i: Nat) -> Nat:
  tree_get.go(t, h, i, Nat.is_lt(i, h))

def to_leaves(xs: List<&2, Nat>, acc: List<&2, Tree>) -> List<&2, Tree>:
  match xs:
    case Nil{}:
      List.reverse(&2, Tree, acc)
    case h <> t:
      to_leaves(t, TLeaf{h} <> acc)

def pairs(xs: List<&2, Tree>, acc: List<&2, Tree>) -> List<&2, Tree>:
  match xs:
    case Nil{}:
      List.reverse(&2, Tree, acc)
    case x <> Nil{}:
      List.reverse(&2, Tree, TNode{x, TLeaf{0n}} <> acc)
    case x <> y <> t:
      pairs(t, TNode{x, y} <> acc)

def tree_root(xs: List<&2, Tree>) -> Tree:
  match xs:
    case Nil{}:
      TLeaf{0n}
    case h <> _:
      h

def tree_rounds(d: Nat, xs: List<&2, Tree>) -> Tree:
  match d:
    case 0n:
      tree_root(xs)
    case 1n+p:
      tree_rounds(p, pairs(xs, Nil{}))

# zeros so that the list has exactly cap entries
def pad(n: Nat, xs: List<&2, Nat>) -> List<&2, Nat>:
  match n:
    case 0n:
      xs
    case 1n+p:
      pad(p, 0n <> xs)

# the smallest depth d with 2^d >= n
def depth_of.go(f: Nat, +n: Nat, +cap: Nat, +d: Nat, z: Bool) -> Nat & Nat:
  match f z:
    case 0n _:
      (d, cap)
    case _ True{}:
      (d, cap)
    case 1n+p False{}:
      +c2 = Nat.mul(cap, 2n)
      depth_of.go(p, n, c2, Nat.add(d, 1n), Nat.is_ge(c2, n))

def depth_of(+n: Nat) -> Nat & Nat:
  depth_of.go(48n, n, 1n, 0n, Nat.is_ge(1n, n))

# a table is a tree and its top half size
type Tab is Data:
  Tab{t: Tree, h: Nat}

def tab_make.fin(xs: List<&2, Nat>, +n: Nat, dc: Nat & Nat) -> Tab:
  (d, +cap) = dc
  Tab{tree_rounds(d, to_leaves(List.append(&2, Nat, xs, pad(Nat.sub(cap, n), Nil{})), Nil{})), Nat.div(cap, 2n)}

def tab_make(xs: List<&2, Nat>, +n: Nat) -> Tab:
  tab_make.fin(xs, n, depth_of(n))

# Snakes
# ------

# forward: how many lines match from (x1, x2), at most r
def slide_f(r: Nat, +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat, +x1: Nat, +x2: Nat, k: Nat, eq: Bool) -> Nat:
  match r eq:
    case 0n _:
      k
    case _ False{}:
      k
    case 1n+p True{}:
      +y1 = Nat.add(x1, 1n)
      +y2 = Nat.add(x2, 1n)
      slide_f(p, ta, ha, tb, hb, y1, y2, Nat.add(k, 1n), Nat.is_eq(tree_get(ta, ha, y1), tree_get(tb, hb, y2)))

# backward: how many lines match going down from (x1, x2), at most r
def slide_b(r: Nat, +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat, +x1: Nat, +x2: Nat, k: Nat, eq: Bool) -> Nat:
  match r eq:
    case 0n _:
      k
    case _ False{}:
      k
    case 1n+p True{}:
      +y1 = Nat.sub(x1, 1n)
      +y2 = Nat.sub(x2, 1n)
      slide_b(p, ta, ha, tb, hb, y1, y2, Nat.add(k, 1n), Nat.is_eq(tree_get(ta, ha, y1), tree_get(tb, hb, y2)))

# Diagonal scans
# --------------
# A K vector is a list of furthest points, one per diagonal of the
# current parity, highest diagonal first. Points are biased by bb so
# that -1 and a step past the box stay natural numbers. A diagonal D
# is d + z, with z = m + 1.

type Scan is Data:
  Scan{k: List<&2, Nat>, snake: Bool}

# forward step: from kvdf[d-1] = lo and kvdf[d+1] = hi
def fscan(c: Nat, lo_list: List<&2, Nat>, +sent: Nat,
  +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat,
  +d: Nat, +hi: Nat, acc: List<&2, Nat>, snake: Bool) -> Scan:
  match c lo_list:
    case 0n _:
      Scan{acc, snake}
    case 1n+p Nil{}:
      +lo = sent
      +v = nat_pick(Nat.is_ge(lo, hi), Nat.add(lo, 1n), hi)
      +i2 = Nat.sub(Nat.add(v, z), d)
      +x1 = Nat.sub(v, bb)
      +x2 = Nat.sub(i2, bb)
      +k = slide_f(Nat.min(Nat.sub(Nat.add(n, bb), v), Nat.sub(Nat.add(m, bb), i2)), ta, ha, tb, hb, x1, x2, 0n, Nat.is_eq(tree_get(ta, ha, x1), tree_get(tb, hb, x2)))
      fscan(p, Nil{}, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), lo, Nat.add(v, k) <> acc, snake || Nat.is_gt(k, 20n))
    case 1n+p w <> t:
      +lo = w
      +v = nat_pick(Nat.is_ge(lo, hi), Nat.add(lo, 1n), hi)
      +i2 = Nat.sub(Nat.add(v, z), d)
      +x1 = Nat.sub(v, bb)
      +x2 = Nat.sub(i2, bb)
      +k = slide_f(Nat.min(Nat.sub(Nat.add(n, bb), v), Nat.sub(Nat.add(m, bb), i2)), ta, ha, tb, hb, x1, x2, 0n, Nat.is_eq(tree_get(ta, ha, x1), tree_get(tb, hb, x2)))
      fscan(p, t, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), lo, Nat.add(v, k) <> acc, snake || Nat.is_gt(k, 20n))

# backward step: from kvdb[d-1] = lo and kvdb[d+1] = hi
def bscan(c: Nat, lo_list: List<&2, Nat>, +sent: Nat,
  +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat, +z: Nat, +bb: Nat,
  +d: Nat, +hi: Nat, acc: List<&2, Nat>, snake: Bool) -> Scan:
  match c lo_list:
    case 0n _:
      Scan{acc, snake}
    case 1n+p Nil{}:
      +lo = sent
      +v = nat_pick(Nat.is_lt(lo, hi), lo, Nat.sub(hi, 1n))
      +i2 = Nat.sub(Nat.add(v, z), d)
      +x1 = Nat.sub(Nat.sub(v, bb), 1n)
      +x2 = Nat.sub(Nat.sub(i2, bb), 1n)
      +k = slide_b(Nat.min(Nat.sub(v, bb), Nat.sub(i2, bb)), ta, ha, tb, hb, x1, x2, 0n, Nat.is_eq(tree_get(ta, ha, x1), tree_get(tb, hb, x2)))
      bscan(p, Nil{}, sent, ta, ha, tb, hb, z, bb, Nat.sub(d, 2n), lo, Nat.sub(v, k) <> acc, snake || Nat.is_gt(k, 20n))
    case 1n+p w <> t:
      +lo = w
      +v = nat_pick(Nat.is_lt(lo, hi), lo, Nat.sub(hi, 1n))
      +i2 = Nat.sub(Nat.add(v, z), d)
      +x1 = Nat.sub(Nat.sub(v, bb), 1n)
      +x2 = Nat.sub(Nat.sub(i2, bb), 1n)
      +k = slide_b(Nat.min(Nat.sub(v, bb), Nat.sub(i2, bb)), ta, ha, tb, hb, x1, x2, 0n, Nat.is_eq(tree_get(ta, ha, x1), tree_get(tb, hb, x2)))
      bscan(p, t, sent, ta, ha, tb, hb, z, bb, Nat.sub(d, 2n), lo, Nat.sub(v, k) <> acc, snake || Nat.is_gt(k, 20n))

# Overlap check
# -------------

type Tag is Data:
  TEnd{}
  TAdvY{}
  TAdvX{}
  THit{}
  TMiss{}

type Found is Data:
  FNone{}
  FHit{v: Nat, d: Nat}

def tag_c(c: Cmp, hit: Bool) -> Tag:
  match c:
    case GT{}:
      TAdvY{}
    case LT{}:
      TAdvX{}
    case EQ{}:
      match hit:
        case True{}:
          THit{}
        case False{}:
          TMiss{}

# flip False: the check is y <= x (forward). True: x <= y (backward).
def tag(xs: List<&2, Nat>, ys: List<&2, Nat>, +e: Nat, +d: Nat, flip: Bool) -> Tag:
  match xs ys:
    case +x <> _ +y <> _:
      tag_c(Nat.cmp(e, d), bool_pick(flip, Nat.is_le(x, y), Nat.is_le(y, x)))
    case _ _:
      TEnd{}

# the first overlap in descending diagonal order
def overlap(f: Nat, +xs: List<&2, Nat>, +d: Nat, +ys: List<&2, Nat>, +e: Nat, +flip: Bool, t: Tag) -> Found:
  match f xs ys t:
    case 1n+p _ _ <> yt TAdvY{}:
      +e2 = Nat.sub(e, 2n)
      overlap(p, xs, d, yt, e2, flip, tag(xs, yt, e2, d, flip))
    case 1n+p _ <> xt _ TAdvX{}:
      +d2 = Nat.sub(d, 2n)
      overlap(p, xt, d2, ys, e, flip, tag(xt, ys, e, d2, flip))
    case 1n+p _ <> xt _ <> yt TMiss{}:
      +d2 = Nat.sub(d, 2n)
      +e2 = Nat.sub(e, 2n)
      overlap(p, xt, d2, yt, e2, flip, tag(xt, yt, e2, d2, flip))
    case _ x <> _ _ THit{}:
      FHit{x, d}
    case _ _ _ _:
      FNone{}

def check(on: Bool, +f: Nat, +xs: List<&2, Nat>, +d: Nat, +ys: List<&2, Nat>, +e: Nat, +flip: Bool) -> Found:
  match on:
    case False{}:
      FNone{}
    case True{}:
      overlap(f, xs, d, ys, e, flip, tag(xs, ys, e, d, flip))

# Heuristics (xdl_split past the cost trigger)
# --------------------------------------------

type Best is Data:
  Best{v: Nat, i1: Nat, i2: Nat}

type Cut is Data:
  Cut{b: Nat, b1: Nat}

type Spl is Data:
  Spl{i1: Nat, i2: Nat, lo: Bool, hi: Bool}

type Dec is Data:
  DNext{}
  DDone{s: Spl}

def absdiff(+a: Nat, +b: Nat) -> Nat:
  nat_pick(Nat.is_gt(a, b), Nat.sub(a, b), Nat.sub(b, a))

# c more lines match going down from (x1, x2)
def snake_down(c: Nat, +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat, +x1: Nat, +x2: Nat, eq: Bool) -> Bool:
  match c eq:
    case _ False{}:
      False{}
    case 0n True{}:
      True{}
    case 1n+p True{}:
      +y1 = Nat.sub(x1, 1n)
      +y2 = Nat.sub(x2, 1n)
      snake_down(p, ta, ha, tb, hb, y1, y2, Nat.is_eq(tree_get(ta, ha, y1), tree_get(tb, hb, y2)))

# c more lines match going up from (x1, x2)
def snake_up(c: Nat, +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat, +x1: Nat, +x2: Nat, eq: Bool) -> Bool:
  match c eq:
    case _ False{}:
      False{}
    case 0n True{}:
      True{}
    case 1n+p True{}:
      +y1 = Nat.add(x1, 1n)
      +y2 = Nat.add(x2, 1n)
      snake_up(p, ta, ha, tb, hb, y1, y2, Nat.is_eq(tree_get(ta, ha, y1), tree_get(tb, hb, y2)))

def fheur(xs: List<&2, Nat>, +d: Nat, +ec: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat,
  +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat, +bv: Nat, +b1: Nat, +b2: Nat) -> Best:
  match xs:
    case Nil{}:
      Best{bv, b1, b2}
    case +w <> t:
      +i1 = Nat.sub(w, bb)
      +i2 = Nat.sub(Nat.sub(Nat.add(w, z), d), bb)
      +v = Nat.sub(Nat.add(i1, i2), absdiff(d, z))
      +ok = Nat.is_gt(v, Nat.mul(4n, ec)) && Nat.is_gt(v, bv) && Nat.is_le(20n, i1) && Nat.is_lt(i1, n) && Nat.is_le(20n, i2) && Nat.is_lt(i2, m) && snake_down(19n, ta, ha, tb, hb, Nat.sub(i1, 1n), Nat.sub(i2, 1n), Nat.is_eq(tree_get(ta, ha, Nat.sub(i1, 1n)), tree_get(tb, hb, Nat.sub(i2, 1n))))
      fheur(t, Nat.sub(d, 2n), ec, n, m, z, bb, ta, ha, tb, hb, nat_pick(ok, v, bv), nat_pick(ok, i1, b1), nat_pick(ok, i2, b2))

def bheur(xs: List<&2, Nat>, +d: Nat, +ec: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat,
  +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat, +bv: Nat, +b1: Nat, +b2: Nat) -> Best:
  match xs:
    case Nil{}:
      Best{bv, b1, b2}
    case +w <> t:
      +i1 = Nat.sub(w, bb)
      +i2 = Nat.sub(Nat.sub(Nat.add(w, z), d), bb)
      +v = Nat.sub(Nat.add(Nat.sub(n, i1), Nat.sub(m, i2)), absdiff(d, Nat.add(n, 1n)))
      +ok = Nat.is_gt(v, Nat.mul(4n, ec)) && Nat.is_gt(v, bv) && Nat.is_lt(0n, i1) && Nat.is_le(Nat.add(i1, 20n), n) && Nat.is_lt(0n, i2) && Nat.is_le(Nat.add(i2, 20n), m) && snake_up(19n, ta, ha, tb, hb, i1, i2, Nat.is_eq(tree_get(ta, ha, i1), tree_get(tb, hb, i2)))
      bheur(t, Nat.sub(d, 2n), ec, n, m, z, bb, ta, ha, tb, hb, nat_pick(ok, v, bv), nat_pick(ok, i1, b1), nat_pick(ok, i2, b2))

# fb is the best sum plus one, so 0 means none yet
def fcut(xs: List<&2, Nat>, +d: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +fb: Nat, +f1: Nat) -> Cut:
  match xs:
    case Nil{}:
      Cut{fb, f1}
    case +w <> t:
      +i0 = Nat.min(Nat.sub(w, bb), n)
      +j0 = Nat.sub(Nat.add(i0, z), d)
      +over = Nat.is_lt(m, j0)
      +i1 = nat_pick(over, Nat.sub(Nat.add(m, d), z), i0)
      +i2 = nat_pick(over, m, j0)
      +s = Nat.add(i1, i2)
      +take = Nat.is_le(fb, s)
      fcut(t, Nat.sub(d, 2n), n, m, z, bb, nat_pick(take, Nat.add(s, 1n), fb), nat_pick(take, i1, f1))

def bcut(xs: List<&2, Nat>, +d: Nat, +z: Nat, +bb: Nat, +fb: Nat, +f1: Nat) -> Cut:
  match xs:
    case Nil{}:
      Cut{fb, f1}
    case +w <> t:
      +i0 = Nat.sub(w, bb)
      +neg = Nat.is_lt(Nat.add(i0, z), d)
      +i1 = nat_pick(neg, Nat.sub(d, z), i0)
      +i2 = nat_pick(neg, 0n, Nat.sub(Nat.add(i0, z), d))
      +s = Nat.add(i1, i2)
      +take = Nat.is_lt(s, fb)
      bcut(t, Nat.sub(d, 2n), z, bb, nat_pick(take, s, fb), nat_pick(take, i1, f1))

def dec.pick.fin(c: Bool, f1: Nat, f2: Nat, b1: Nat, b2: Nat) -> Dec:
  match c:
    case True{}:
      DDone{Spl{f1, f2, True{}, False{}}}
    case False{}:
      DDone{Spl{b1, b2, False{}, True{}}}

def dec.pick(f: Cut, b: Cut, +n: Nat, +m: Nat) -> Dec:
  match f b:
    case Cut{+fb, +f1} Cut{+bb, +b1}:
      dec.pick.fin(Nat.is_lt(Nat.sub(Nat.add(n, m), bb), Nat.sub(fb, 1n)), f1, Nat.sub(Nat.sub(fb, 1n), f1), b1, Nat.sub(bb, b1))

# the cost cutoff: return the furthest reaching point
def dec.cut(on: Bool, +fk: List<&2, Nat>, +fmax: Nat, +bk: List<&2, Nat>, +bmax: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat) -> Dec:
  match on:
    case False{}:
      DNext{}
    case True{}:
      dec.pick(fcut(fk, fmax, n, m, z, bb, 0n, 0n), bcut(bk, bmax, z, bb, Nat.add(Nat.add(n, m), 10n), 0n), n, m)

def dec.bheur(r: Best, +ec: Nat, +mx: Nat, +fk: List<&2, Nat>, +fmax: Nat, +bk: List<&2, Nat>, +bmax: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat) -> Dec:
  match r:
    case Best{0n, _, _}:
      dec.cut(Nat.is_ge(ec, mx), fk, fmax, bk, bmax, n, m, z, bb)
    case Best{1n+_, i1, i2}:
      DDone{Spl{i1, i2, False{}, True{}}}

def dec.fheur(r: Best, +ec: Nat, +mx: Nat, +fk: List<&2, Nat>, +fmax: Nat, +bk: List<&2, Nat>, +bmax: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat,
  +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat) -> Dec:
  match r:
    case Best{0n, _, _}:
      dec.bheur(bheur(bk, bmax, ec, n, m, z, bb, ta, ha, tb, hb, 0n, 0n, 0n), ec, mx, fk, fmax, bk, bmax, n, m, z, bb)
    case Best{1n+_, i1, i2}:
      DDone{Spl{i1, i2, True{}, False{}}}

def dec.heur(on: Bool, +ec: Nat, +mx: Nat, +fk: List<&2, Nat>, +fmax: Nat, +bk: List<&2, Nat>, +bmax: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat,
  +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat) -> Dec:
  match on:
    case False{}:
      dec.cut(Nat.is_ge(ec, mx), fk, fmax, bk, bmax, n, m, z, bb)
    case True{}:
      dec.fheur(fheur(fk, fmax, ec, n, m, z, bb, ta, ha, tb, hb, 0n, 0n, 0n), ec, mx, fk, fmax, bk, bmax, n, m, z, bb, ta, ha, tb, hb)

def decide(mn: Bool, snake: Bool, +ec: Nat, +mx: Nat, +fk: List<&2, Nat>, +fmax: Nat, +bk: List<&2, Nat>, +bmax: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat,
  +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat) -> Dec:
  match mn:
    case True{}:
      DNext{}
    case False{}:
      dec.heur(snake && Nat.is_gt(ec, 256n), ec, mx, fk, fmax, bk, bmax, n, m, z, bb, ta, ha, tb, hb)

# xdl_split
# ---------

type Phase is Data:
  PStart{fk: List<&2, Nat>, bk: List<&2, Nat>}
  PFwd{s: Scan, bk: List<&2, Nat>}
  PChkF{r: Found, fk: List<&2, Nat>, bk: List<&2, Nat>, snake: Bool}
  PBwd{s: Scan, fk: List<&2, Nat>, snake: Bool}
  PChkB{r: Found, fk: List<&2, Nat>, bk: List<&2, Nat>, snake: Bool}
  PDec{d: Dec, fk: List<&2, Nat>, bk: List<&2, Nat>}

# the next edge of a diagonal range: out while inside the box, else in
def edge_lo(+x: Nat) -> Nat:
  nat_pick(Nat.is_gt(x, 1n), Nat.sub(x, 1n), Nat.add(x, 1n))

def edge_hi(+x: Nat, +dmax: Nat) -> Nat:
  nat_pick(Nat.is_lt(x, dmax), Nat.add(x, 1n), Nat.sub(x, 1n))

def span(+lo: Nat, +hi: Nat) -> Nat:
  nat_pick(Nat.is_le(lo, hi), Nat.add(Nat.div(Nat.sub(hi, lo), 2n), 1n), 0n)

def fstart(c: Nat, expand: Bool, k: List<&2, Nat>, +sent: Nat,
  +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +d: Nat) -> Scan:
  match expand k:
    case True{} xs:
      fscan(c, xs, sent, ta, ha, tb, hb, n, m, z, bb, d, sent, Nil{}, False{})
    case False{} h <> t:
      fscan(c, t, sent, ta, ha, tb, hb, n, m, z, bb, d, h, Nil{}, False{})
    case False{} Nil{}:
      fscan(c, Nil{}, sent, ta, ha, tb, hb, n, m, z, bb, d, sent, Nil{}, False{})

def bstart(c: Nat, expand: Bool, k: List<&2, Nat>, +sent: Nat,
  +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat, +z: Nat, +bb: Nat, +d: Nat) -> Scan:
  match expand k:
    case True{} xs:
      bscan(c, xs, sent, ta, ha, tb, hb, z, bb, d, sent, Nil{}, False{})
    case False{} h <> t:
      bscan(c, t, sent, ta, ha, tb, hb, z, bb, d, h, Nil{}, False{})
    case False{} Nil{}:
      bscan(c, Nil{}, sent, ta, ha, tb, hb, z, bb, d, sent, Nil{}, False{})

def hit_spl(+v: Nat, +d: Nat, +z: Nat, +bb: Nat) -> Spl:
  Spl{Nat.sub(v, bb), Nat.sub(Nat.sub(Nat.add(v, z), d), bb), True{}, True{}}

# one def with a phase argument: each loop step moves one phase on
def split_go(f: Nat, +ec: Nat, +mn: Bool, +mx: Nat, +ta: Tree, +ha: Nat, +tb: Tree, +hb: Nat,
  +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +odd: Bool, +fmin: Nat, +fmax: Nat, +bmin: Nat, +bmax: Nat, st: Phase) -> Spl:
  match f st:
    case 0n _:
      Spl{0n, 0n, True{}, True{}}
    case 1n+p PStart{fk, bk}:
      +dmax = Nat.add(n, z)
      +lo = edge_lo(fmin)
      +hi = edge_hi(fmax, dmax)
      split_go(p, ec, mn, mx, ta, ha, tb, hb, n, m, z, bb, odd, lo, hi, bmin, bmax,
        PFwd{fstart(span(lo, hi), Nat.is_lt(fmax, dmax), fk, Nat.sub(bb, 1n), ta, ha, tb, hb, n, m, z, bb, hi), bk})
    case 1n+p PFwd{Scan{kr, sn}, +bk}:
      +fk = List.reverse(&2, Nat, kr)
      split_go(p, ec, mn, mx, ta, ha, tb, hb, n, m, z, bb, odd, fmin, fmax, bmin, bmax,
        PChkF{check(odd, Nat.add(Nat.mul(2n, ec), 6n), fk, fmax, bk, bmax, False{}), fk, bk, sn})
    case 1n+p PChkF{FHit{v, d}, _, _, _}:
      hit_spl(v, d, z, bb)
    case 1n+p PChkF{FNone{}, fk, bk, sn}:
      +dmax = Nat.add(n, z)
      +lo = edge_lo(bmin)
      +hi = edge_hi(bmax, dmax)
      split_go(p, ec, mn, mx, ta, ha, tb, hb, n, m, z, bb, odd, fmin, fmax, lo, hi,
        PBwd{bstart(span(lo, hi), Nat.is_lt(bmax, dmax), bk, Nat.add(Nat.mul(3n, bb), Nat.add(n, m)), ta, ha, tb, hb, z, bb, hi), fk, sn})
    case 1n+p PBwd{Scan{kr, bs}, +fk, sn}:
      +bk = List.reverse(&2, Nat, kr)
      split_go(p, ec, mn, mx, ta, ha, tb, hb, n, m, z, bb, odd, fmin, fmax, bmin, bmax,
        PChkB{check(Bool.not(odd), Nat.add(Nat.mul(2n, ec), 6n), bk, bmax, fk, fmax, True{}), fk, bk, sn || bs})
    case 1n+p PChkB{FHit{v, d}, _, _, _}:
      hit_spl(v, d, z, bb)
    case 1n+p PChkB{FNone{}, +fk, +bk, sn}:
      split_go(p, ec, mn, mx, ta, ha, tb, hb, n, m, z, bb, odd, fmin, fmax, bmin, bmax,
        PDec{decide(mn, sn, ec, mx, fk, fmax, bk, bmax, n, m, z, bb, ta, ha, tb, hb), fk, bk})
    case 1n+p PDec{DDone{s}, _, _}:
      s
    case 1n+p PDec{DNext{}, fk, bk}:
      split_go(p, Nat.add(ec, 1n), mn, mx, ta, ha, tb, hb, n, m, z, bb, odd, fmin, fmax, bmin, bmax, PStart{fk, bk})

def split.run(+mn: Bool, +mx: Nat, ta: Tab, tb: Tab, +n: Nat, +m: Nat) -> Spl:
  match ta tb:
    case Tab{+t1, +h1} Tab{+t2, +h2}:
      +z = Nat.add(m, 1n)
      +bb = Nat.add(Nat.add(n, m), 5n)
      split_go(Nat.mul(8n, Nat.add(Nat.add(n, m), 4n)), 1n, mn, mx, t1, h1, t2, h2, n, m, z, bb,
        Nat.is_eq(Nat.mod(Nat.add(n, m), 2n), 1n), z, z, Nat.add(n, 1n), Nat.add(n, 1n), PStart{[bb], [Nat.add(bb, n)]})

# xdl_split over a whole box: the box is (0, 0) to (n, m)
def split(+mn: Bool, +mx: Nat, a: List<&2, Nat>, b: List<&2, Nat>, +n: Nat, +m: Nat) -> Spl:
  split.run(mn, mx, tab_make(a, n), tab_make(b, m), n, m)

# xdl_recs_cmp
# ------------

type Strip is Data:
  Strip{a: List<&2, Nat>, b: List<&2, Nat>, k: Nat}

def heads_eq(a: List<&2, Nat>, b: List<&2, Nat>) -> Bool:
  match a b:
    case x <> _ y <> _:
      Nat.is_eq(x, y)
    case _ _:
      False{}

def strip_h(+a: List<&2, Nat>, +b: List<&2, Nat>, k: Nat, eq: Bool) -> Strip:
  match a b:
    case _ <> t _ <> u:
      match eq:
        case True{}:
          strip_h(t, u, Nat.add(k, 1n), heads_eq(t, u))
        case False{}:
          Strip{a, b, k}
    case _ _:
      Strip{a, b, k}

type Go is Data:
  GStart{mn: Bool, a: List<&2, Nat>, b: List<&2, Nat>}
  GMarks{a: List<&2, Bool>, b: List<&2, Bool>}
  GBad{a: List<&2, Bool>, b: List<&2, Bool>}
  GBox{k: Nat, j: Nat, n: Nat, m: Nat, a1: List<&2, Nat>, a2: List<&2, Nat>, b1: List<&2, Nat>, b2: List<&2, Nat>, lo: Bool, hi: Bool}

# False for k lines, x, then False for j lines
def wrap(+k: Nat, +j: Nat, x: List<&2, Bool>) -> List<&2, Bool>:
  repeat(k, False{}, List.append(&2, Bool, x, repeat(j, False{}, Nil{})))

def prep.box.fin(bad: Bool, +k: Nat, +j: Nat, +n: Nat, +m: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>, +i1: Nat, +i2: Nat, lo: Bool, hi: Bool) -> Go:
  match bad:
    case True{}:
      GBad{wrap(k, j, repeat(n, True{}, Nil{})), wrap(k, j, repeat(m, True{}, Nil{}))}
    case False{}:
      GBox{k, j, n, m, List.take(&2, Nat, a, i1), List.drop(&2, Nat, a, i1), List.take(&2, Nat, b, i2), List.drop(&2, Nat, b, i2), lo, hi}

def prep.box(+k: Nat, +j: Nat, +n: Nat, +m: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>, s: Spl) -> Go:
  match s:
    case Spl{+i1, +i2, lo, hi}:
      +bad = Nat.is_gt(i1, n) || Nat.is_gt(i2, m) || (Nat.is_eq(i1, 0n) && Nat.is_eq(i2, 0n)) || (Nat.is_eq(i1, n) && Nat.is_eq(i2, m))
      prep.box.fin(bad, k, j, n, m, a, b, i1, i2, lo, hi)

def prep.mid(+mn: Bool, +mx: Nat, +k: Nat, +j: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>) -> Go:
  match a b:
    case Nil{} _:
      GMarks{wrap(k, j, Nil{}), wrap(k, j, repeat(List.length(&2, Nat, b), True{}, Nil{}))}
    case _ Nil{}:
      GMarks{wrap(k, j, repeat(List.length(&2, Nat, a), True{}, Nil{})), wrap(k, j, Nil{})}
    case _ _:
      +n = List.length(&2, Nat, a)
      +m = List.length(&2, Nat, b)
      prep.box(k, j, n, m, a, b, split(mn, mx, a, b, n, m))

def prep.tail(+mn: Bool, +mx: Nat, +k: Nat, s: Strip) -> Go:
  match s:
    case Strip{ra, rb, j}:
      prep.mid(mn, mx, k, j, List.reverse(&2, Nat, ra), List.reverse(&2, Nat, rb))

def prep.head(+mn: Bool, +mx: Nat, s: Strip) -> Go:
  match s:
    case Strip{a, b, k}:
      +ra = List.reverse(&2, Nat, a)
      +rb = List.reverse(&2, Nat, b)
      prep.tail(mn, mx, k, strip_h(ra, rb, 0n, heads_eq(ra, rb)))

def prep(+mn: Bool, +mx: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>) -> Go:
  prep.head(mn, mx, strip_h(a, b, 0n, heads_eq(a, b)))

def bor(a: Bool, b: Bool) -> Bool:
  a || b

def run.join(+k: Nat, +j: Nat, x: Run, y: Run) -> Run:
  match x y:
    case Run{Marks{a1, b1}, o1, e1} Run{Marks{a2, b2}, o2, e2}:
      Run{Marks{wrap(k, j, List.append(&2, Bool, a1, a2)), wrap(k, j, List.append(&2, Bool, b1, b2))}, o1 || o2, e1 || e2}

# depth is the box-depth fuel; ph steps from GStart to the prepared box
def go(+depth: Nat, ph: Nat, st: Go, +par: Nat, +mx: Nat) -> Run:
  match depth ph st:
    case _ 1n+q GStart{mn, a, b}:
      go(depth, q, prep(mn, mx, a, b), par, mx)
    case _ _ GMarks{a, b}:
      Run{Marks{a, b}, False{}, False{}}
    case _ _ GBad{a, b}:
      Run{Marks{a, b}, False{}, True{}}
    case 0n _ GBox{+k, +j, n, m, _, _, _, _, _, _}:
      Run{Marks{wrap(k, j, repeat(n, True{}, Nil{})), wrap(k, j, repeat(m, True{}, Nil{}))}, True{}, False{}}
    case 1n+p _ GBox{k, j, _, _, a1, a2, b1, b2, lo, hi}:
      match par:
        case 0n:
          run.join(k, j, go(p, 1n, GStart{lo, a1, b1}, 0n, mx), go(p, 1n, GStart{hi, a2, b2}, 0n, mx))
        case 1n+q:
          x y = go(p, 1n, GStart{lo, a1, b1}, q, mx) go(p, 1n, GStart{hi, a2, b2}, q, mx)
          run.join(k, j, x, y)
    case _ _ _:
      Run{Marks{Nil{}, Nil{}}, False{}, True{}}

def rec_ids(xs: List<&2, Rec>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Rec{i, _} <> t:
      i <> rec_ids(t)

# xdl_bogosqrt: i <<= 1 once per two bits of n
def bogosqrt.go(f: Nat, +n: Nat, +i: Nat) -> Nat:
  match f n:
    case 0n _:
      i
    case _ 0n:
      i
    case 1n+p 1n+_:
      bogosqrt.go(p, Nat.div(n, 4n), Nat.mul(i, 2n))

def compare.run(+mn: Bool, +ai: List<&2, Nat>, +bi: List<&2, Nat>, +n: Nat, +m: Nat) -> Run:
  +nd = Nat.add(Nat.add(n, m), 3n)
  +root = bogosqrt.go(48n, nd, 1n)
  go(Nat.add(n, m), 1n, GStart{mn, ai, bi}, 6n, nat_pick(Nat.is_gt(root, 256n), root, 256n))

# xdl_recs_cmp over two whole files
def compare(need_min: Bool, a: List<&2, Rec>, b: List<&2, Rec>) -> Run:
  +ai = rec_ids(a)
  +bi = rec_ids(b)
  compare.run(need_min, ai, bi, List.length(&2, Nat, ai), List.length(&2, Nat, bi))

# xdl_change_compact
# ------------------
# Changed runs are a list of groups. The other file is a table with one
# entry per unchanged line boundary: 1 if a changed run sits there.

type Grp is Data:
  Grp{s: Nat, e: Nat}

# the working group, its neighbours, and the two marks that C keeps in
# earliest_end and end_matching_other (0 is none)
type St is Data:
  St{s: Nat, e: Nat, k: Nat, em: Nat, ee: Nat, prev: List<&2, Grp>, next: List<&2, Grp>}

def groups(mask: List<&2, Bool>, +i: Nat, +s: Nat, inside: Bool, acc: List<&2, Grp>) -> List<&2, Grp>:
  match mask inside:
    case Nil{} True{}:
      List.reverse(&2, Grp, Grp{s, i} <> acc)
    case Nil{} False{}:
      List.reverse(&2, Grp, acc)
    case True{} <> t True{}:
      groups(t, Nat.add(i, 1n), s, True{}, acc)
    case True{} <> t False{}:
      groups(t, Nat.add(i, 1n), i, True{}, acc)
    case False{} <> t True{}:
      groups(t, Nat.add(i, 1n), 0n, False{}, Grp{s, i} <> acc)
    case False{} <> t False{}:
      groups(t, Nat.add(i, 1n), 0n, False{}, acc)

# one Nat per boundary between unchanged lines: 1 when a run sits there
def bounds(mask: List<&2, Bool>, seen: Bool, acc: List<&2, Nat>) -> List<&2, Nat>:
  match mask:
    case Nil{}:
      List.reverse(&2, Nat, nat_pick(seen, 1n, 0n) <> acc)
    case True{} <> t:
      bounds(t, True{}, acc)
    case False{} <> t:
      bounds(t, False{}, nat_pick(seen, 1n, 0n) <> acc)

def go_flag(+tg: Tree, +hg: Nat, +k: Nat) -> Bool:
  Nat.is_eq(tree_get(tg, hg, k), 1n)

def can_up(+ta: Tree, +ha: Nat, +s: Nat, +e: Nat) -> Bool:
  Nat.is_gt(s, 0n) && Nat.is_eq(tree_get(ta, ha, Nat.sub(s, 1n)), tree_get(ta, ha, Nat.sub(e, 1n)))

def can_down(+ta: Tree, +ha: Nat, +n: Nat, +s: Nat, +e: Nat) -> Bool:
  Nat.is_lt(e, n) && Nat.is_eq(tree_get(ta, ha, s), tree_get(ta, ha, e))

# does the upward loop continue? target bounds e; until_go stops at a
# boundary where the other file has a run
def more_up(+ta: Tree, +ha: Nat, +tg: Tree, +hg: Nat, +target: Nat, until_go: Bool, +s: Nat, +e: Nat, +k: Nat) -> Bool:
  can_up(ta, ha, s, e) && Nat.is_gt(e, target) && (Bool.not(until_go) || Bool.not(go_flag(tg, hg, k)))

def pop_prev(c: Bool, +ps: Nat, +pe: Nat, pt: List<&2, Grp>) -> List<&2, Grp>:
  match c:
    case True{}:
      pt
    case False{}:
      Grp{ps, pe} <> pt

def pop_next(c: Bool, +ns: Nat, +ne: Nat, nt: List<&2, Grp>) -> List<&2, Grp>:
  match c:
    case True{}:
      nt
    case False{}:
      Grp{ns, ne} <> nt

# group_slide_up and group_previous, while more_up holds
def su.go(f: Nat, can: Bool, prev: List<&2, Grp>, +ta: Tree, +ha: Nat, +tg: Tree, +hg: Nat, +target: Nat, +until_go: Bool,
  +s: Nat, +e: Nat, +k: Nat, +em: Nat, +ee: Nat, next: List<&2, Grp>) -> St:
  match f can prev:
    case 0n _ xs:
      St{s, e, k, em, ee, xs, next}
    case _ False{} xs:
      St{s, e, k, em, ee, xs, next}
    case 1n+p True{} Nil{}:
      +s1 = Nat.sub(s, 1n)
      +e1 = Nat.sub(e, 1n)
      +k1 = Nat.sub(k, 1n)
      su.go(p, more_up(ta, ha, tg, hg, target, until_go, s1, e1, k1), Nil{}, ta, ha, tg, hg, target, until_go, s1, e1, k1, em, ee, next)
    case 1n+p True{} Grp{+ps, +pe} <> pt:
      +s1 = Nat.sub(s, 1n)
      +e1 = Nat.sub(e, 1n)
      +k1 = Nat.sub(k, 1n)
      +c = Nat.is_eq(pe, s1)
      +s2 = nat_pick(c, ps, s1)
      su.go(p, more_up(ta, ha, tg, hg, target, until_go, s2, e1, k1), pop_prev(c, ps, pe, pt), ta, ha, tg, hg, target, until_go, s2, e1, k1, em, ee, next)

def su(f: Nat, +ta: Tree, +ha: Nat, +tg: Tree, +hg: Nat, +target: Nat, +until_go: Bool,
  +s: Nat, +e: Nat, +k: Nat, +em: Nat, +ee: Nat, prev: List<&2, Grp>, next: List<&2, Grp>, can: Bool) -> St:
  su.go(f, can, prev, ta, ha, tg, hg, target, until_go, s, e, k, em, ee, next)

# group_slide_down and group_next, as far as possible
def sd.go(f: Nat, can: Bool, next: List<&2, Grp>, +ta: Tree, +ha: Nat, +tg: Tree, +hg: Nat, +n: Nat,
  +s: Nat, +e: Nat, +k: Nat, +em: Nat, +ee: Nat, prev: List<&2, Grp>) -> St:
  match f can next:
    case 0n _ xs:
      St{s, e, k, em, ee, prev, xs}
    case _ False{} xs:
      St{s, e, k, em, ee, prev, xs}
    case 1n+p True{} Nil{}:
      +s1 = Nat.add(s, 1n)
      +e1 = Nat.add(e, 1n)
      +k1 = Nat.add(k, 1n)
      sd.go(p, can_down(ta, ha, n, s1, e1), Nil{}, ta, ha, tg, hg, n, s1, e1, k1, nat_pick(go_flag(tg, hg, k1), e1, em), ee, prev)
    case 1n+p True{} Grp{+ns, +ne} <> nt:
      +s1 = Nat.add(s, 1n)
      +e1 = Nat.add(e, 1n)
      +k1 = Nat.add(k, 1n)
      +c = Nat.is_eq(ns, e1)
      +e2 = nat_pick(c, ne, e1)
      sd.go(p, can_down(ta, ha, n, s1, e2), pop_next(c, ns, ne, nt), ta, ha, tg, hg, n, s1, e2, k1, nat_pick(go_flag(tg, hg, k1), e2, em), ee, prev)

def sd(f: Nat, +ta: Tree, +ha: Nat, +tg: Tree, +hg: Nat, +n: Nat,
  +s: Nat, +e: Nat, +k: Nat, +em: Nat, +ee: Nat, prev: List<&2, Grp>, next: List<&2, Grp>, can: Bool) -> St:
  sd.go(f, can, next, ta, ha, tg, hg, n, s, e, k, em, ee, prev)

# one pass of the do-while: up as far as possible, then down
def round.down(+ta: Tree, +ha: Nat, +tg: Tree, +hg: Nat, +n: Nat, st: St) -> St:
  match st:
    case St{+s, +e, +k, _, _, prev, next}:
      sd(n, ta, ha, tg, hg, n, s, e, k, nat_pick(go_flag(tg, hg, k), e, 0n), e, prev, next, can_down(ta, ha, n, s, e))

def round(+ta: Tree, +ha: Nat, +tg: Tree, +hg: Nat, +n: Nat, st: St) -> St:
  match st:
    case St{+s, +e, +k, _, _, prev, next}:
      round.down(ta, ha, tg, hg, n, su(n, ta, ha, tg, hg, 0n, False{}, s, e, k, 0n, 0n, prev, next, can_up(ta, ha, s, e)))

def st_size(st: St) -> Nat:
  match st:
    case St{s, e, _, _, _, _, _}:
      Nat.sub(e, s)

# repeat rounds until the group stops growing
def rounds(f: Nat, +ta: Tree, +ha: Nat, +tg: Tree, +hg: Nat, +n: Nat, +st: St, again: Bool) -> St:
  match f again:
    case 0n _:
      st
    case _ False{}:
      st
    case 1n+p True{}:
      +st2 = round(ta, ha, tg, hg, n, st)
      rounds(p, ta, ha, tg, hg, n, st2, Bool.not(Nat.is_eq(st_size(st), st_size(st2))))

# Indent heuristic
# ----------------

type M2 is Data:
  M2{ind: Nat, blank: Nat}

type Ps is Data:
  PGo{b: Nat}
  PStop{m: M2}

def ps_blank.fin(cap: Bool, +b1: Nat) -> Ps:
  match cap:
    case True{}:
      PStop{M2{1n, 20n}}
    case False{}:
      PGo{b1}

def ps_blank(+b1: Nat) -> Ps:
  ps_blank.fin(Nat.is_eq(b1, 20n), b1)

def ps_step(+b: Nat, e: Nat) -> Ps:
  match e:
    case 0n:
      ps_blank(Nat.add(b, 1n))
    case 1n+c:
      PStop{M2{1n+c, b}}

# scan up from line i for the nearest non-blank line
def pre(f: Nat, +ti: Tree, +hi: Nat, +i: Nat, st: Ps) -> M2:
  match f st:
    case _ PStop{r}:
      r
    case 0n PGo{b}:
      M2{0n, b}
    case 1n+p PGo{+b}:
      pre(p, ti, hi, Nat.sub(i, 1n), ps_step(b, tree_get(ti, hi, i)))

# scan down from line i for the nearest non-blank line
def post(f: Nat, +ti: Tree, +hi: Nat, +i: Nat, st: Ps) -> M2:
  match f st:
    case _ PStop{r}:
      r
    case 0n PGo{b}:
      M2{0n, b}
    case 1n+p PGo{+b}:
      post(p, ti, hi, Nat.add(i, 1n), ps_step(b, tree_get(ti, hi, i)))

type Sc is Data:
  Sc{eff: Nat, pos: Nat, neg: Nat}

def sc_add(x: Sc, y: Sc) -> Sc:
  match x y:
    case Sc{a, b, c} Sc{d, e, f}:
      Sc{Nat.add(a, d), Nat.add(b, e), Nat.add(c, f)}

def rel_outdent(any: Bool, more: Bool) -> Sc:
  match any more:
    case True{} _:
      Sc{0n, 17n, 0n}
    case False{} True{}:
      Sc{0n, 24n, 0n}
    case False{} False{}:
      Sc{0n, 23n, 0n}

def rel_cmp(c: Cmp, any: Bool, +ind: Nat, +post_i: Nat) -> Sc:
  match c:
    case GT{}:
      match any:
        case True{}:
          Sc{0n, 10n, 0n}
        case False{}:
          Sc{0n, 0n, 4n}
    case EQ{}:
      Sc{0n, 0n, 0n}
    case LT{}:
      rel_outdent(any, Nat.is_gt(post_i, 0n) && Nat.is_gt(post_i, ind))

def rel_pen.fin(none: Bool, c: Cmp, any: Bool, +ind: Nat, +post_i: Nat) -> Sc:
  match none:
    case True{}:
      Sc{0n, 0n, 0n}
    case False{}:
      rel_cmp(c, any, ind, post_i)

def rel_pen(+ind: Nat, +pre_i: Nat, any: Bool, +post_i: Nat) -> Sc:
  rel_pen.fin(Nat.is_eq(ind, 0n) || Nat.is_eq(pre_i, 0n), Nat.cmp(ind, pre_i), any, ind, post_i)

# score_add_split over one measure_split
def score(+eof: Bool, +cur: Nat, m1: M2, m2: M2) -> Sc:
  match m1 m2:
    case M2{+pi, +pb} M2{+qi, +qb}:
      +is_blank = Nat.is_eq(cur, 0n)
      +post_b = nat_pick(is_blank, Nat.add(qb, 1n), 0n)
      +total = Nat.add(pb, post_b)
      +ind = nat_pick(is_blank, qi, cur)
      +start = nat_pick(Nat.is_eq(pi, 0n) && Nat.is_eq(pb, 0n), 1n, 0n)
      +end = nat_pick(eof, 21n, 0n)
      sc_add(Sc{ind, Nat.add(Nat.add(start, end), Nat.mul(6n, post_b)), Nat.mul(30n, total)}, rel_pen(ind, pi, Nat.is_gt(total, 0n), qi))

def measure(+ti: Tree, +hi: Nat, +n: Nat, +split: Nat) -> Sc:
  +eof = Nat.is_ge(split, n)
  score(eof, nat_pick(eof, 0n, tree_get(ti, hi, split)),
    pre(Nat.min(split, 21n), ti, hi, Nat.sub(split, 1n), PGo{0n}),
    post(Nat.min(Nat.sub(n, Nat.add(split, 1n)), 21n), ti, hi, Nat.add(split, 1n), PGo{0n}))

# score_cmp(s, b) <= 0
def le_score.fin(c: Cmp, +lhs: Nat, +rhs: Nat) -> Bool:
  match c:
    case LT{}:
      Nat.is_le(lhs, Nat.add(rhs, 60n))
    case EQ{}:
      Nat.is_le(lhs, rhs)
    case GT{}:
      Nat.is_le(Nat.add(lhs, 60n), rhs)

def le_score(s: Sc, b: Sc) -> Bool:
  match s b:
    case Sc{e1, p1, n1} Sc{e2, p2, n2}:
      le_score.fin(Nat.cmp(e1, e2), Nat.add(p1, n2), Nat.add(p2, n1))

def sc_pick(c: Bool, a: Sc, b: Sc) -> Sc:
  match c:
    case True{}:
      a
    case False{}:
      b

# bs is the best shift plus one, so 0 means none yet
def hloop(f: Nat, +ti: Tree, +hi: Nat, +n: Nat, +gs: Nat, +shift: Nat, +bs: Nat, +best: Sc) -> Nat:
  match f:
    case 0n:
      bs
    case 1n+p:
      +sc = sc_add(measure(ti, hi, n, shift), measure(ti, hi, n, Nat.sub(shift, gs)))
      +take = Nat.is_eq(bs, 0n) || le_score(sc, best)
      hloop(p, ti, hi, n, gs, Nat.add(shift, 1n), nat_pick(take, Nat.add(shift, 1n), bs), sc_pick(take, sc, best))

def heur_slide(+ta: Tree, +ha: Nat, +tg: Tree, +hg: Nat, +target: Nat, st: St) -> St:
  match st:
    case St{+s, +e, +k, +em, +ee, prev, next}:
      su(e, ta, ha, tg, hg, target, False{}, s, e, k, em, ee, prev, next, more_up(ta, ha, tg, hg, target, False{}, s, e, k))

def indent_shift(+ti: Tree, +hi: Nat, +n: Nat, +s: Nat, +e: Nat, +ee: Nat) -> Nat:
  +gs = Nat.sub(e, s)
  +a = Nat.max(ee, Nat.sub(e, Nat.add(gs, 1n)))
  +first = Nat.max(a, Nat.sub(e, 100n))
  Nat.sub(hloop(Nat.add(Nat.sub(e, first), 1n), ti, hi, n, gs, first, 0n, Sc{0n, 0n, 0n}), 1n)

def align_other(+ta: Tree, +ha: Nat, +tg: Tree, +hg: Nat, st: St) -> St:
  match st:
    case St{+s, +e, +k, +em, +ee, prev, next}:
      su(e, ta, ha, tg, hg, 0n, True{}, s, e, k, em, ee, prev, next, more_up(ta, ha, tg, hg, 0n, True{}, s, e, k))

def after_em.heur(+ta: Tree, +ha: Nat, +ti: Tree, +hi: Nat, +tg: Tree, +hg: Nat, +n: Nat, st: St) -> St:
  match st:
    case St{+s, +e, +k, +em, +ee, prev, next}:
      heur_slide(ta, ha, tg, hg, indent_shift(ti, hi, n, s, e, ee), St{s, e, k, em, ee, prev, next})

def after_em(em: Nat, ind: Bool, +ta: Tree, +ha: Nat, +ti: Tree, +hi: Nat, +tg: Tree, +hg: Nat, +n: Nat, +st: St) -> St:
  match em ind:
    case 1n+_ _:
      align_other(ta, ha, tg, hg, st)
    case 0n False{}:
      st
    case 0n True{}:
      after_em.heur(ta, ha, ti, hi, tg, hg, n, st)

type CpR is Data:
  CDone{prev: List<&2, Grp>}
  CGo{st: St}

def choose.fin(same: Bool, em: Nat, ind: Bool, +ta: Tree, +ha: Nat, +ti: Tree, +hi: Nat, +tg: Tree, +hg: Nat, +n: Nat, +st: St) -> St:
  match same:
    case True{}:
      st
    case False{}:
      after_em(em, ind, ta, ha, ti, hi, tg, hg, n, st)

def choose(ind: Bool, +ta: Tree, +ha: Nat, +ti: Tree, +hi: Nat, +tg: Tree, +hg: Nat, +n: Nat, st: St) -> St:
  match st:
    case St{+s, +e, +k, +em, +ee, prev, next}:
      choose.fin(Nat.is_eq(e, ee), em, ind, ta, ha, ti, hi, tg, hg, n, St{s, e, k, em, ee, prev, next})

def st_next(+e: Nat, +k: Nat, prev: List<&2, Grp>, next: List<&2, Grp>) -> CpR:
  match next:
    case Nil{}:
      CDone{prev}
    case Grp{+ns, ne} <> nt:
      CGo{St{ns, ne, Nat.add(k, Nat.sub(ns, e)), 0n, 0n, prev, nt}}

def st_done(st: St) -> CpR:
  match st:
    case St{+s, +e, k, _, _, prev, next}:
      st_next(e, k, Grp{s, e} <> prev, next)

# one group of the main loop in xdl_change_compact
def step(ind: Bool, +ta: Tree, +ha: Nat, +ti: Tree, +hi: Nat, +tg: Tree, +hg: Nat, +n: Nat, st: St) -> CpR:
  st_done(choose(ind, ta, ha, ti, hi, tg, hg, n, rounds(Nat.add(n, 2n), ta, ha, tg, hg, n, st, True{})))

# out of fuel: the working group joins the processed list unchanged
def st_flush(st: St) -> List<&2, Grp>:
  match st:
    case St{s, e, _, _, _, prev, next}:
      List.append(&2, Grp, List.reverse(&2, Grp, next), Grp{s, e} <> prev)

def cp(f: Nat, +ind: Bool, +ta: Tree, +ha: Nat, +ti: Tree, +hi: Nat, +tg: Tree, +hg: Nat, +n: Nat, r: CpR) -> List<&2, Grp>:
  match f r:
    case _ CDone{prev}:
      prev
    case 0n CGo{st}:
      st_flush(st)
    case 1n+p CGo{st}:
      cp(p, ind, ta, ha, ti, hi, tg, hg, n, step(ind, ta, ha, ti, hi, tg, hg, n, st))

# groups in descending order become a mask of n lines
def mask_of(gs: List<&2, Grp>, +at: Nat, acc: List<&2, Bool>) -> List<&2, Bool>:
  match gs:
    case Nil{}:
      repeat(at, False{}, acc)
    case Grp{+s, +e} <> t:
      mask_of(t, s, repeat(Nat.sub(e, s), True{}, repeat(Nat.sub(at, e), False{}, acc)))

def rec_inds(xs: List<&2, Rec>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Rec{_, Blank{}} <> t:
      0n <> rec_inds(t)
    case Rec{_, Col{c}} <> t:
      Nat.add(c, 1n) <> rec_inds(t)

def compact.first(gs: List<&2, Grp>) -> CpR:
  match gs:
    case Nil{}:
      CDone{Nil{}}
    case Grp{+s, e} <> t:
      CGo{St{s, e, s, 0n, 0n, Nil{}, t}}

def compact.run(+ind: Bool, ta: Tab, ti: Tab, tg: Tab, +n: Nat, gs: List<&2, Grp>) -> List<&2, Bool>:
  match ta ti tg:
    case Tab{+t1, +h1} Tab{+t2, +h2} Tab{+t3, +h3}:
      mask_of(cp(Nat.add(n, 2n), ind, t1, h1, t2, h2, t3, h3, n, compact.first(gs)), n, Nil{})

# one xdl_change_compact pass over file a: the new flags of a. The flags
# of b are read and never written.
def compact(indent: Bool, +a: List<&2, Rec>, b: List<&2, Rec>,
  ma: List<&2, Bool>, mb: List<&2, Bool>) -> List<&2, Bool>:
  +n = List.length(&2, Rec, a)
  +ob = bounds(mb, False{}, Nil{})
  compact.run(indent, tab_make(rec_ids(a), n), tab_make(rec_inds(a), n), tab_make(ob, List.length(&2, Nat, ob)), n, groups(ma, 0n, 0n, False{}, Nil{}))

# xdl_build_script
# ----------------

type Rn is Data:
  Rn{c: Nat, rest: List<&2, Bool>}

def run_of(mask: List<&2, Bool>, k: Nat) -> Rn:
  match mask:
    case True{} <> t:
      run_of(t, Nat.add(k, 1n))
    case False{} <> t:
      Rn{k, False{} <> t}
    case Nil{}:
      Rn{k, Nil{}}

def bs_rest(xs: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      Nil{}
    case _ <> t:
      t

type Bs is Data:
  BGo{ma: List<&2, Bool>, mb: List<&2, Bool>, i1: Nat, i2: Nat}
  BHunk{a: Rn, b: Rn, i1: Nat, i2: Nat}
  BEnd{}

def bs_step(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +i1: Nat, +i2: Nat) -> Bs:
  match ma mb:
    case Nil{} Nil{}:
      BEnd{}
    case False{} <> ta False{} <> tb:
      BGo{ta, tb, Nat.add(i1, 1n), Nat.add(i2, 1n)}
    case _ _:
      BHunk{run_of(ma, 0n), run_of(mb, 0n), i1, i2}

def build_go(f: Nat, st: Bs, acc: List<&2, Hunk>) -> List<&2, Hunk>:
  match f st:
    case 0n _:
      List.reverse(&2, Hunk, acc)
    case _ BEnd{}:
      List.reverse(&2, Hunk, acc)
    case 1n+p BGo{+ma, +mb, +i1, +i2}:
      build_go(p, bs_step(ma, mb, i1, i2), acc)
    case 1n+p BHunk{Rn{+c1, ra}, Rn{+c2, rb}, +i1, +i2}:
      +j1 = Nat.add(i1, c1)
      +j2 = Nat.add(i2, c2)
      build_go(p, BGo{ra, rb, j1, j2}, Hunk{i1, i2, c1, c2} <> acc)

# xdl_build_script
def build_script(marks: Marks) -> List<&2, Hunk>:
  match marks:
    case Marks{+ma, +mb}:
      build_go(Nat.mul(2n, Nat.add(Nat.add(List.length(&2, Bool, ma), List.length(&2, Bool, mb)), 2n)), BGo{ma, mb, 0n, 0n}, Nil{})

# get_indent
# ----------

type Is is Data:
  IGo{r: Nat}
  IStop{r: Nat}

def is_ws(+c: U32) -> Bool:
  U32.is_eq(c, 9) || U32.is_eq(c, 10) || U32.is_eq(c, 13) || U32.is_eq(c, 32)

def ind_next(+c: U32, +r: Nat) -> Nat:
  nat_pick(U32.is_eq(c, 32), Nat.add(r, 1n), nat_pick(U32.is_eq(c, 9), Nat.add(r, Nat.sub(8n, Nat.mod(r, 8n))), r))

def ind_clamp(cap: Bool, +r: Nat) -> Is:
  match cap:
    case True{}:
      IStop{200n}
    case False{}:
      IGo{r}

def ind_step.ws(+c: U32, +r: Nat) -> Is:
  +x = ind_next(c, r)
  ind_clamp(Nat.is_ge(x, 200n), x)

def ind_step(ws: Bool, +c: U32, +r: Nat) -> Is:
  match ws:
    case False{}:
      IStop{r}
    case True{}:
      ind_step.ws(c, r)

def ind_go(line: List<&2, U32>, st: Is) -> Indent:
  match line st:
    case _ IStop{r}:
      Col{r}
    case Nil{} IGo{_}:
      Blank{}
    case +c <> t IGo{+r}:
      ind_go(t, ind_step(is_ws(c), c, r))

# get_indent: the indent of a line of bytes, with a tab to the next
# multiple of 8, clamped at 200
def get_indent(line: List<&2, U32>) -> Indent:
  ind_go(line, IGo{0n})

# xdl_diff
# --------

type Out is Data:
  Out{h: List<&2, Hunk>, ran_out: Bool, bad_split: Bool}

def diff.fin(+ind: Bool, +a: List<&2, Rec>, +b: List<&2, Rec>, r: Run) -> Out:
  match r:
    case Run{Marks{ma, +mb}, o, e}:
      +ma2 = compact(ind, a, b, ma, mb)
      Out{build_script(Marks{ma2, compact(ind, b, a, mb, ma2)}), o, e}

def diff.full(f: Flags, +a: List<&2, Rec>, +b: List<&2, Rec>) -> Out:
  match f:
    case Flags{m, ind}:
      diff.fin(ind, a, b, compare(m, a, b))

def diff.full.h(o: Out) -> List<&2, Hunk>:
  match o:
    case Out{h, _, _}:
      h

# xdl_do_diff, xdl_change_compact (both files), xdl_build_script
def diff(f: Flags, +a: List<&2, Rec>, +b: List<&2, Rec>) -> List<&2, Hunk>:
  diff.full.h(diff.full(f, a, b))

# The shell: parse a case file, print each case
# ---------------------------------------------

def push(c: Bool, +cur: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match c:
    case True{}:
      cur <> acc
    case False{}:
      acc

def nums(bytes: List<&2, U32>, +cur: Nat, +inside: Bool, acc: List<&2, Nat>) -> List<&2, Nat>:
  match bytes:
    case Nil{}:
      List.reverse(&2, Nat, push(inside, cur, acc))
    case +c <> t:
      +digit = U32.is_ge(c, 48) && U32.is_le(c, 57)
      nums(t, nat_pick(digit, Nat.add(Nat.mul(cur, 10n), Nat.sub(U32.to_nat(c), 48n)), 0n), digit, push(inside && Bool.not(digit), cur, acc))

type P is Data:
  P{recs: List<&2, Rec>, rest: List<&2, Nat>}

def enc_indent(e: Nat) -> Indent:
  match e:
    case 0n:
      Blank{}
    case 1n+c:
      Col{c}

def take_recs(n: Nat, xs: List<&2, Nat>, acc: List<&2, Rec>) -> P:
  match n xs:
    case 0n ys:
      P{List.reverse(&2, Rec, acc), ys}
    case 1n+p i <> j <> t:
      take_recs(p, t, Rec{i, enc_indent(j)} <> acc)
    case _ _:
      P{List.reverse(&2, Rec, acc), Nil{}}

type C is Data:
  C{f: Flags, a: List<&2, Rec>, b: List<&2, Rec>, rest: List<&2, Nat>}

def parse.b(f: Flags, a: List<&2, Rec>, pb: P) -> C:
  match pb:
    case P{b, rest}:
      C{f, a, b, rest}

def parse.a(f: Flags, pa: P) -> C:
  match pa:
    case P{a, n2 <> t}:
      parse.b(f, a, take_recs(n2, t, Nil{}))
    case P{a, Nil{}}:
      C{f, a, Nil{}, Nil{}}

def nat_bool(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+_:
      True{}

def parse(xs: List<&2, Nat>) -> C:
  match xs:
    case m <> i <> n <> t:
      parse.a(Flags{nat_bool(m), nat_bool(i)}, take_recs(n, t, Nil{}))
    case _:
      C{Flags{False{}, False{}}, Nil{}, Nil{}, Nil{}}

def bit(b: Bool) -> String:
  match b:
    case True{}:
      "1"
    case False{}:
      "0"

def show_hunks(h: List<&2, Hunk>) -> String:
  match h:
    case Nil{}:
      ""
    case Hunk{i1, i2, c1, c2} <> t:
      Nat.show(i1) ++ " " ++ Nat.show(i2) ++ " " ++ Nat.show(c1) ++ " " ++ Nat.show(c2) ++ "\n" ++ show_hunks(t)

def show_out(o: Out) -> String:
  match o:
    case Out{+h, ran, bad}:
      Nat.show(List.length(&2, Hunk, h)) ++ " " ++ bit(ran) ++ " " ++ bit(bad) ++ "\n" ++ show_hunks(h)

def emit(count: Nat, c: C) -> IO(Unit):
  match count c:
    case 0n _:
      IO.pure(Unit, Unit{})
    case 1n+p C{f, a, b, rest}:
      do IO<Unit>:
        IO.write(show_out(diff.full(f, a, b)))
        emit(p, parse(rest))

def run(xs: List<&2, Nat>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.die(Unit, 2, "empty case file")
    case count <> t:
      emit(count, parse(t))

def main.read(r: Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Unit):
  match r:
    case Fail{e}:
      IO.die(Unit, 1, "cannot read the case file")
    case Done{bytes}:
      run(nums(bytes, 0n, False{}, Nil{}))

def main.close(p: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Unit):
  (f, r) = p
  do IO<Unit>:
    File.close(f)
    main.read(r)

def main.open(r: Result<&1, &1, U32 & String, File>) -> IO(Unit):
  match r:
    case Fail{e}:
      IO.die(Unit, 1, "cannot open the case file")
    case Done{f}:
      do IO<Unit>:
        p : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, 2147483647)
        main.close(p)

def path_of(args: List<String>) -> String:
  match args:
    case _ <> p <> _:
      p
    case _:
      ""

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    r : Result<&1, &1, U32 & String, File> <- File.open(path_of(args), "r")
    main.open(r)
