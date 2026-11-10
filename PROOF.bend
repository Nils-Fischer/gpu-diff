# xdiff: proofs of the laws in LAWS.bend.
#
#   bend PROOF.bend

import Base
import ./main.bend as Xd
import ./SPEC.bend as Spec
import ./LAWS.bend as Laws

# Logic
# -----

def tf_disc(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def tf_empty(e: {True{} == False{} : Bool}) -> Empty:
  %e : tf_disc(_)
  Unit{}

def absurd(-A: Type, e: Empty) -> A:
  match e:

def ex_tf(-A: Type, e: {True{} == False{} : Bool}) -> A:
  absurd(A, tf_empty(e))

def ex_ft(-A: Type, e: {False{} == True{} : Bool}) -> A:
  absurd(A, tf_empty(Equal.sym(Bool, False{}, True{}, e)))

# Nat arithmetic
# --------------

def add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def add_succ(a: Nat, -b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_succ(p, b) : {1n+Nat.add(p, 1n+b) == 1n+_ : Nat}
      {==}

def add_one_left(a: Nat, -p: Nat) -> {Nat.add(Nat.add(a, 1n), p) == Nat.add(a, 1n+p) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+q:
      %add_one_left(q, p) : {1n+Nat.add(Nat.add(q, 1n), p) == 1n+_ : Nat}
      {==}

def ge_false_lt(a: Nat, b: Nat, e: {Nat.is_ge(a, b) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      ex_tf({Nat.is_lt(0n, 0n) == True{} : Bool}, e)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      ex_tf({Nat.is_lt(1n+p, 0n) == True{} : Bool}, e)
    case 1n+p 1n+q:
      ge_false_lt(p, q, e)

def lt_false_ge(a: Nat, b: Nat, e: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_ge(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      ex_tf({Nat.is_ge(0n, 1n+q) == True{} : Bool}, e)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      lt_false_ge(p, q, e)

def lt_ge_clash(-A: Type, a: Nat, b: Nat, l: {Nat.is_lt(a, b) == True{} : Bool}, g: {Nat.is_ge(a, b) == True{} : Bool}) -> A:
  match a b:
    case 0n 0n:
      ex_ft(A, l)
    case 0n 1n+q:
      ex_ft(A, g)
    case 1n+p 0n:
      ex_ft(A, l)
    case 1n+p 1n+q:
      lt_ge_clash(A, p, q, l, g)

def min_of_lt(a: Nat, b: Nat, e: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      ex_ft({Nat.min(1n+p, 0n) == 1n+p : Nat}, e)
    case 1n+p 1n+q:
      %min_of_lt(p, q, e) : {1n+Nat.min(p, q) == 1n+_ : Nat}
      {==}

def min_of_ge(a: Nat, b: Nat, e: {Nat.is_ge(a, b) == True{} : Bool}) -> {Nat.min(a, b) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      ex_ft({Nat.min(0n, 1n+q) == 1n+q : Nat}, e)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      %min_of_ge(p, q, e) : {1n+Nat.min(p, q) == 1n+_ : Nat}
      {==}

def ge_zero(a: Nat) -> {Nat.is_ge(a, 0n) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def ge_add(a: Nat, b: Nat, +c: Nat, e: {Nat.is_ge(a, b) == True{} : Bool}) -> {Nat.is_ge(Nat.add(a, c), b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      ge_zero(c)
    case 0n 1n+q:
      ex_ft({Nat.is_ge(Nat.add(0n, c), 1n+q) == True{} : Bool}, e)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      ge_add(p, q, c, e)

# Bytes
# -----

def word_fin_eq(ab: Bool, bb: Bool, t: Cmp, e: {Cmp.is_eq(Word.cmp.fin(ab, bb, t)) == True{} : Bool}) -> {t == EQ{} : Cmp}:
  match ab bb t:
    case _ _ LT{}:
      ex_ft({LT{} == EQ{} : Cmp}, e)
    case _ _ EQ{}:
      {==}
    case _ _ GT{}:
      ex_ft({GT{} == EQ{} : Cmp}, e)

def bool_cmp_eq(a: Bool, b: Bool, e: {Cmp.is_eq(Bool.cmp(a, b)) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      ex_ft({False{} == True{} : Bool}, e)
    case True{} False{}:
      ex_ft({True{} == False{} : Bool}, e)
    case True{} True{}:
      {==}

def word_fin_head(ab: Bool, bb: Bool, t: Cmp, e: {Cmp.is_eq(Word.cmp.fin(ab, bb, t)) == True{} : Bool}) -> {ab == bb : Bool}:
  match ab bb t:
    case a b LT{}:
      ex_ft({a == b : Bool}, e)
    case a b EQ{}:
      bool_cmp_eq(a, b, e)
    case a b GT{}:
      ex_ft({a == b : Bool}, e)

def word_eq(+n: Nat, a: Word(n), b: Word(n), +e: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          %word_fin_head(ab, bb, Word.cmp(p, at, bt), e) : {WCon{ab, at} == WCon{_, bt} : Word(1n+p)}
          %word_eq(p, at, bt, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), Word.cmp(p, at, bt), EQ{}, word_fin_eq(ab, bb, Word.cmp(p, at, bt), e))) : {WCon{ab, at} == WCon{ab, _} : Word(1n+p)}
          {==}

def u32_eq(a: U32, b: U32, +e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, word_eq(32n, x, y, e))

def sy(-A: Type, -a: A, -b: A, e: {a == b : A}) -> {b == a : A}:
  Equal.sym(A, a, b, e)

def cast_lt(-x: Nat, -y: Nat, -b: Nat, e: {y == x : Nat}, h: {Nat.is_lt(y, b) == True{} : Bool}) -> {Nat.is_lt(x, b) == True{} : Bool}:
  %e : {Nat.is_lt(_, b) == True{} : Bool}
  h

def cast_ge(-x: Nat, -y: Nat, -b: Nat, e: {y == x : Nat}, h: {Nat.is_ge(y, b) == True{} : Bool}) -> {Nat.is_ge(x, b) == True{} : Bool}:
  %e : {Nat.is_ge(_, b) == True{} : Bool}
  h

def lt_add_nge.go(g: Bool, +a: Nat, +b: Nat, +c: Nat, eg: {Nat.is_ge(a, b) == g : Bool},
  h: {Nat.is_lt(Nat.add(a, c), b) == True{} : Bool}) -> {Nat.is_ge(a, b) == False{} : Bool}:
  match g:
    case False{}:
      eg
    case True{}:
      lt_ge_clash({Nat.is_ge(a, b) == False{} : Bool}, Nat.add(a, c), b, h, ge_add(a, b, c, eg))

def lt_add_nge(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_lt(Nat.add(a, c), b) == True{} : Bool}) -> {Nat.is_ge(a, b) == False{} : Bool}:
  lt_add_nge.go(Nat.is_ge(a, b), a, b, c, {==}, h)

def lt_true_nge(a: Nat, b: Nat, e: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_ge(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      ex_ft({Nat.is_ge(0n, 0n) == False{} : Bool}, e)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      ex_ft({Nat.is_ge(1n+p, 0n) == False{} : Bool}, e)
    case 1n+p 1n+q:
      lt_true_nge(p, q, e)

# List append
# -----------

def app_nil(a, -A: Kind(a), xs: List<a, A>) -> {List.append(a, A, xs, Nil{}) == xs : List<a, A>}:
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      Equal.cong(List<a, A>, List<a, A>, x => h <> x, List.append(a, A, t, Nil{}), t, app_nil(a, A, t))

def app_assoc(+xs: List<&2, U32>, ys: List<&2, U32>, zs: List<&2, U32>) ->
  {List.append(&2, U32, List.append(&2, U32, xs, ys), zs) == List.append(&2, U32, xs, List.append(&2, U32, ys, zs)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      Equal.cong(List<&2, U32>, List<&2, U32>, x => h <> x, List.append(&2, U32, List.append(&2, U32, t, ys), zs), List.append(&2, U32, t, List.append(&2, U32, ys, zs)), app_assoc(t, ys, zs))

def spaces_add(k: Nat, -d: Nat) -> {Spec.spaces(Nat.add(k, d)) == List.append(&2, U32, Spec.spaces(k), Spec.spaces(d)) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, x => 32 <> x, Spec.spaces(Nat.add(p, d)), List.append(&2, U32, Spec.spaces(p), Spec.spaces(d)), spaces_add(p, d))

# get_indent
# ----------

def ind_stop(l: List<&2, U32>, -r: Nat) -> {Xd.ind_go(l, Xd.IStop{r}) == Xd.Col{r} : Xd.Indent}:
  match l:
    case Nil{}:
      {==}
    case h <> t:
      {==}

# below the clamp, k spaces only add k
def ind_nc(+k: Nat, +r: Nat, u: List<&2, U32>, h: {Nat.is_lt(Nat.add(r, k), 200n) == True{} : Bool}) ->
  {Xd.ind_go(List.append(&2, U32, Spec.spaces(k), u), Xd.IGo{r}) == Xd.ind_go(u, Xd.IGo{Nat.add(r, k)}) : Xd.Indent}:
  match k:
    case 0n:
      %sy(Nat, Nat.add(r, 0n), r, add_zero(r)) : {Xd.ind_go(u, Xd.IGo{r}) == Xd.ind_go(u, Xd.IGo{_}) : Xd.Indent}
      {==}
    case 1n+p:
      +h1 = {cast_lt(Nat.add(Nat.add(r, 1n), p), Nat.add(r, 1n+p), 200n, sy(Nat, Nat.add(Nat.add(r, 1n), p), Nat.add(r, 1n+p), add_one_left(r, p)), h) : {Nat.is_lt(Nat.add(Nat.add(r, 1n), p), 200n) == True{} : Bool}}
      %sy(Bool, Nat.is_ge(Nat.add(r, 1n), 200n), False{}, lt_add_nge(Nat.add(r, 1n), 200n, p, h1)) : {Xd.ind_go(List.append(&2, U32, Spec.spaces(p), u), Xd.ind_clamp(_, Nat.add(r, 1n))) == Xd.ind_go(u, Xd.IGo{Nat.add(r, 1n+p)}) : Xd.Indent}
      %add_one_left(r, p) : {Xd.ind_go(List.append(&2, U32, Spec.spaces(p), u), Xd.IGo{Nat.add(r, 1n)}) == Xd.ind_go(u, Xd.IGo{_}) : Xd.Indent}
      ind_nc(p, Nat.add(r, 1n), u, h1)

def cap_step(g: Bool, +x: Nat, l: List<&2, U32>, eg: {Nat.is_ge(x, 200n) == g : Bool},
  ih: {Nat.is_lt(x, 200n) == True{} : Bool} -> {Xd.ind_go(l, Xd.IGo{x}) == Xd.Col{200n} : Xd.Indent}) ->
  {Xd.ind_go(l, Xd.ind_clamp(g, x)) == Xd.Col{200n} : Xd.Indent}:
  match g:
    case True{}:
      ind_stop(l, 200n)
    case False{}:
      ih(ge_false_lt(x, 200n, eg))

# reaching 200 yields column 200, whatever follows
def ind_cap(+k: Nat, +r: Nat, +u: List<&2, U32>, rlt: {Nat.is_lt(r, 200n) == True{} : Bool}, h: {Nat.is_ge(Nat.add(r, k), 200n) == True{} : Bool}) ->
  {Xd.ind_go(List.append(&2, U32, Spec.spaces(k), u), Xd.IGo{r}) == Xd.Col{200n} : Xd.Indent}:
  match k:
    case 0n:
      lt_ge_clash({Xd.ind_go(u, Xd.IGo{r}) == Xd.Col{200n} : Xd.Indent}, r, 200n, rlt, cast_ge(r, Nat.add(r, 0n), 200n, add_zero(r), h))
    case 1n+p:
      +h1 = {cast_ge(Nat.add(Nat.add(r, 1n), p), Nat.add(r, 1n+p), 200n, sy(Nat, Nat.add(Nat.add(r, 1n), p), Nat.add(r, 1n+p), add_one_left(r, p)), h) : {Nat.is_ge(Nat.add(Nat.add(r, 1n), p), 200n) == True{} : Bool}}
      cap_step(Nat.is_ge(Nat.add(r, 1n), 200n), Nat.add(r, 1n), List.append(&2, U32, Spec.spaces(p), u), {==}, l => ind_cap(p, Nat.add(r, 1n), u, l, h1))

def rw_nc(+k: Nat, +u: List<&2, U32>, h: {Nat.is_lt(k, 200n) == True{} : Bool}) ->
  {Xd.ind_go(u, Xd.IGo{k}) == Xd.get_indent(List.append(&2, U32, Spec.spaces(k), u)) : Xd.Indent}:
  sy(Xd.Indent, Xd.get_indent(List.append(&2, U32, Spec.spaces(k), u)), Xd.ind_go(u, Xd.IGo{k}), ind_nc(k, 0n, u, h))

def rw_cap(+k: Nat, +u: List<&2, U32>, g: {Nat.is_ge(k, 200n) == True{} : Bool}) ->
  {Xd.Col{200n} == Xd.get_indent(List.append(&2, U32, Spec.spaces(k), u)) : Xd.Indent}:
  sy(Xd.Indent, Xd.get_indent(List.append(&2, U32, Spec.spaces(k), u)), Xd.Col{200n}, ind_cap(k, 0n, u, {==}, g))

def spaces_go(c: Bool, +n: Nat, +h: U32, e: {Spec.is_space(h) == False{} : Bool}, +t: List<&2, U32>, +ec: {Nat.is_lt(n, 200n) == c : Bool}) ->
  {Xd.get_indent(List.append(&2, U32, Spec.spaces(n), h <> t)) == Xd.Col{Nat.min(n, 200n)} : Xd.Indent}:
  match c:
    case True{}:
      %rw_nc(n, h <> t, ec) : {_ == Xd.Col{Nat.min(n, 200n)} : Xd.Indent}
      %sy(Bool, Spec.is_space(h), False{}, e) : {Xd.ind_go(t, Xd.ind_step(_, h, n)) == Xd.Col{Nat.min(n, 200n)} : Xd.Indent}
      %sy(Nat, Nat.min(n, 200n), n, min_of_lt(n, 200n, ec)) : {Xd.ind_go(t, Xd.IStop{n}) == Xd.Col{_} : Xd.Indent}
      ind_stop(t, n)
    case False{}:
      +ge = {lt_false_ge(n, 200n, ec) : {Nat.is_ge(n, 200n) == True{} : Bool}}
      %sy(Nat, Nat.min(n, 200n), 200n, min_of_ge(n, 200n, ge)) : {Xd.get_indent(List.append(&2, U32, Spec.spaces(n), h <> t)) == Xd.Col{_} : Xd.Indent}
      ind_cap(n, 0n, h <> t, {==}, ge)

def Laws.indent_spaces(n, h, e, t):
  spaces_go(Nat.is_lt(n, 200n), n, h, e, t, {==})

def blank_go(c: Bool, +n: Nat, +ec: {Nat.is_lt(n, 200n) == c : Bool}) ->
  {Xd.get_indent(List.append(&2, U32, Spec.spaces(n), Nil{})) == Spec.blank_or_cap(c) : Xd.Indent}:
  match c:
    case True{}:
      ind_nc(n, 0n, Nil{}, ec)
    case False{}:
      ind_cap(n, 0n, Nil{}, {==}, lt_false_ge(n, 200n, ec))

def Laws.indent_blank(n):
  %app_nil(&2, U32, Spec.spaces(n)) : {Xd.get_indent(_) == Spec.blank_or_cap(Nat.is_lt(n, 200n)) : Xd.Indent}
  blank_go(Nat.is_lt(n, 200n), n, {==})

def tab_core.go(g: Bool, +d: Nat, +k: Nat, +t: List<&2, U32>, rlt: {Nat.is_lt(k, 200n) == True{} : Bool}, eg: {Nat.is_ge(Nat.add(k, d), 200n) == g : Bool}) ->
  {Xd.ind_go(List.append(&2, U32, Spec.spaces(d), t), Xd.IGo{k}) == Xd.ind_go(t, Xd.ind_clamp(g, Nat.add(k, d))) : Xd.Indent}:
  match g:
    case True{}:
      %sy(Xd.Indent, Xd.ind_go(t, Xd.IStop{200n}), Xd.Col{200n}, ind_stop(t, 200n)) : {Xd.ind_go(List.append(&2, U32, Spec.spaces(d), t), Xd.IGo{k}) == _ : Xd.Indent}
      ind_cap(d, k, t, rlt, eg)
    case False{}:
      ind_nc(d, k, t, ge_false_lt(Nat.add(k, d), 200n, eg))

def tab_rhs(+k: Nat, +d: Nat, +t: List<&2, U32>) ->
  {List.append(&2, U32, Spec.spaces(Nat.add(k, d)), t) == List.append(&2, U32, Spec.spaces(k), List.append(&2, U32, Spec.spaces(d), t)) : List<&2, U32>}:
  %sy(List<&2, U32>, Spec.spaces(Nat.add(k, d)), List.append(&2, U32, Spec.spaces(k), Spec.spaces(d)), spaces_add(k, d)) : {List.append(&2, U32, _, t) == List.append(&2, U32, Spec.spaces(k), List.append(&2, U32, Spec.spaces(d), t)) : List<&2, U32>}
  app_assoc(Spec.spaces(k), Spec.spaces(d), t)

def tab_go(c: Bool, +k: Nat, +t: List<&2, U32>, +ec: {Nat.is_lt(k, 200n) == c : Bool}) ->
  {Xd.get_indent(List.append(&2, U32, Spec.spaces(k), 9 <> t)) == Xd.get_indent(List.append(&2, U32, Spec.spaces(k), List.append(&2, U32, Spec.spaces(Nat.sub(8n, Nat.mod(k, 8n))), t))) : Xd.Indent}:
  match c:
    case True{}:
      +d = Nat.sub(8n, Nat.mod(k, 8n))
      %rw_nc(k, 9 <> t, ec) : {_ == Xd.get_indent(List.append(&2, U32, Spec.spaces(k), List.append(&2, U32, Spec.spaces(d), t))) : Xd.Indent}
      %rw_nc(k, List.append(&2, U32, Spec.spaces(d), t), ec) : {Xd.ind_go(9 <> t, Xd.IGo{k}) == _ : Xd.Indent}
      Equal.sym(Xd.Indent, Xd.ind_go(List.append(&2, U32, Spec.spaces(d), t), Xd.IGo{k}), Xd.ind_go(9 <> t, Xd.IGo{k}), tab_core.go(Nat.is_ge(Nat.add(k, d), 200n), d, k, t, ec, {==}))
    case False{}:
      +ge = {lt_false_ge(k, 200n, ec) : {Nat.is_ge(k, 200n) == True{} : Bool}}
      +d = Nat.sub(8n, Nat.mod(k, 8n))
      %rw_cap(k, 9 <> t, ge) : {_ == Xd.get_indent(List.append(&2, U32, Spec.spaces(k), List.append(&2, U32, Spec.spaces(d), t))) : Xd.Indent}
      Equal.sym(Xd.Indent, Xd.get_indent(List.append(&2, U32, Spec.spaces(k), List.append(&2, U32, Spec.spaces(d), t))), Xd.Col{200n}, ind_cap(k, 0n, List.append(&2, U32, Spec.spaces(d), t), {==}, ge))

def Laws.indent_tab(k, t):
  %sy(List<&2, U32>, List.append(&2, U32, Spec.spaces(Nat.add(k, Nat.sub(8n, Nat.mod(k, 8n)))), t), List.append(&2, U32, Spec.spaces(k), List.append(&2, U32, Spec.spaces(Nat.sub(8n, Nat.mod(k, 8n))), t)), tab_rhs(k, Nat.sub(8n, Nat.mod(k, 8n)), t)) : {Xd.get_indent(List.append(&2, U32, Spec.spaces(k), 9 <> t)) == Xd.get_indent(_) : Xd.Indent}
  tab_go(Nat.is_lt(k, 200n), k, t, {==})

def line_end_keep.ten(+k: Nat, +t: List<&2, U32>, lt: {Nat.is_lt(k, 200n) == True{} : Bool}) ->
  {Xd.ind_go(10 <> t, Xd.IGo{k}) == Xd.ind_go(t, Xd.IGo{k}) : Xd.Indent}:
  %sy(Bool, Nat.is_ge(k, 200n), False{}, lt_true_nge(k, 200n, lt)) : {Xd.ind_go(t, Xd.ind_clamp(_, k)) == Xd.ind_go(t, Xd.IGo{k}) : Xd.Indent}
  {==}

def line_end_keep.cr(+k: Nat, +t: List<&2, U32>, lt: {Nat.is_lt(k, 200n) == True{} : Bool}) ->
  {Xd.ind_go(13 <> t, Xd.IGo{k}) == Xd.ind_go(t, Xd.IGo{k}) : Xd.Indent}:
  %sy(Bool, Nat.is_ge(k, 200n), False{}, lt_true_nge(k, 200n, lt)) : {Xd.ind_go(t, Xd.ind_clamp(_, k)) == Xd.ind_go(t, Xd.IGo{k}) : Xd.Indent}
  {==}

def line_end_keep(x: Bool, y: Bool, +c: U32, +k: Nat, +t: List<&2, U32>, lt: {Nat.is_lt(k, 200n) == True{} : Bool},
  ex: {U32.is_eq(c, 10) == x : Bool}, ey: {U32.is_eq(c, 13) == y : Bool}, e: {Bool.or(x, y) == True{} : Bool}) ->
  {Xd.ind_go(c <> t, Xd.IGo{k}) == Xd.ind_go(t, Xd.IGo{k}) : Xd.Indent}:
  match x y:
    case True{} _:
      %sy(U32, c, 10, u32_eq(c, 10, ex)) : {Xd.ind_go(_ <> t, Xd.IGo{k}) == Xd.ind_go(t, Xd.IGo{k}) : Xd.Indent}
      line_end_keep.ten(k, t, lt)
    case False{} True{}:
      %sy(U32, c, 13, u32_eq(c, 13, ey)) : {Xd.ind_go(_ <> t, Xd.IGo{k}) == Xd.ind_go(t, Xd.IGo{k}) : Xd.Indent}
      line_end_keep.cr(k, t, lt)
    case False{} False{}:
      ex_ft({Xd.ind_go(c <> t, Xd.IGo{k}) == Xd.ind_go(t, Xd.IGo{k}) : Xd.Indent}, e)

def line_end_go(c: Bool, +k: Nat, +ch: U32, e: {Spec.is_line_end(ch) == True{} : Bool}, +t: List<&2, U32>, +ec: {Nat.is_lt(k, 200n) == c : Bool}) ->
  {Xd.get_indent(List.append(&2, U32, Spec.spaces(k), ch <> t)) == Xd.get_indent(List.append(&2, U32, Spec.spaces(k), t)) : Xd.Indent}:
  match c:
    case True{}:
      %rw_nc(k, ch <> t, ec) : {_ == Xd.get_indent(List.append(&2, U32, Spec.spaces(k), t)) : Xd.Indent}
      %rw_nc(k, t, ec) : {Xd.ind_go(ch <> t, Xd.IGo{k}) == _ : Xd.Indent}
      line_end_keep(U32.is_eq(ch, 10), U32.is_eq(ch, 13), ch, k, t, ec, {==}, {==}, e)
    case False{}:
      +ge = {lt_false_ge(k, 200n, ec) : {Nat.is_ge(k, 200n) == True{} : Bool}}
      %rw_cap(k, ch <> t, ge) : {_ == Xd.get_indent(List.append(&2, U32, Spec.spaces(k), t)) : Xd.Indent}
      Equal.sym(Xd.Indent, Xd.get_indent(List.append(&2, U32, Spec.spaces(k), t)), Xd.Col{200n}, ind_cap(k, 0n, t, {==}, ge))

def Laws.indent_line_end(k, c, e, t):
  line_end_go(Nat.is_lt(k, 200n), k, c, e, t, {==})

# Inequalities
# ------------

def le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      le_refl(p)

def le_zero(a: Nat) -> {Nat.is_le(0n, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def le_trans(a: Nat, b: Nat, +c: Nat, x: {Nat.is_le(a, b) == True{} : Bool}, y: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ _:
      le_zero(c)
    case 1n+p 0n _:
      ex_ft({Nat.is_le(1n+p, c) == True{} : Bool}, x)
    case 1n+p 1n+q 0n:
      ex_ft({Nat.is_le(1n+p, 0n) == True{} : Bool}, y)
    case 1n+p 1n+q 1n+r:
      le_trans(p, q, r, x, y)

def le_step(a: Nat, b: Nat, x: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      ex_ft({Nat.is_le(1n+p, 1n+0n) == True{} : Bool}, x)
    case 1n+p 1n+q:
      le_step(p, q, x)

def le_mono(a: Nat, +b: Nat, +c: Nat, +d: Nat, x: {Nat.is_le(a, b) == True{} : Bool}, y: {Nat.is_le(c, d) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      y
    case 0n 1n+q:
      le_step(Nat.add(0n, c), Nat.add(q, d), le_mono(0n, q, c, d, le_zero(q), y))
    case 1n+p 0n:
      ex_ft({Nat.is_le(Nat.add(1n+p, c), Nat.add(0n, d)) == True{} : Bool}, x)
    case 1n+p 1n+q:
      le_mono(p, q, c, d, x, y)

def le_ne_lt(a: Nat, b: Nat, x: {Nat.is_le(a, b) == True{} : Bool}, n: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      ex_tf({Nat.is_le(1n+0n, 0n) == True{} : Bool}, n)
    case 0n 1n+q:
      le_zero(q)
    case 1n+p 0n:
      ex_ft({Nat.is_le(1n+1n+p, 0n) == True{} : Bool}, x)
    case 1n+p 1n+q:
      le_ne_lt(p, q, x, n)

def gt_false_le(a: Nat, b: Nat, n: {Nat.is_gt(a, b) == False{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      ex_tf({Nat.is_le(1n+p, 0n) == True{} : Bool}, n)
    case 1n+p 1n+q:
      gt_false_le(p, q, n)

def eq_zero_false(a: Nat, n: {Nat.is_eq(a, 0n) == False{} : Bool}) -> {Nat.is_le(1n, a) == True{} : Bool}:
  match a:
    case 0n:
      ex_tf({Nat.is_le(1n, 0n) == True{} : Bool}, n)
    case 1n+p:
      le_zero(p)

def sub_le(+a: Nat, +b: Nat) -> {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      le_refl(p)
    case 1n+p 1n+q:
      le_step(Nat.sub(p, q), p, sub_le(p, q))

# subtracting one or more lowers a value inside its range
def sub_lt(+a: Nat, +b: Nat, x: {Nat.is_le(1n, b) == True{} : Bool}, y: {Nat.is_le(b, a) == True{} : Bool}) -> {Nat.is_le(1n+Nat.sub(a, b), a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      ex_ft({Nat.is_le(1n+Nat.sub(0n, 0n), 0n) == True{} : Bool}, x)
    case 0n 1n+q:
      ex_ft({Nat.is_le(1n+Nat.sub(0n, 1n+q), 0n) == True{} : Bool}, y)
    case 1n+p 0n:
      ex_ft({Nat.is_le(1n+Nat.sub(1n+p, 0n), 1n+p) == True{} : Bool}, x)
    case 1n+p 1n+q:
      sub_le(p, q)

# Boolean connectives
# -------------------

def or_false_l(a: Bool, -b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      e

def or_false_r(a: Bool, -b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      e
    case True{}:
      ex_tf({b == False{} : Bool}, e)

def corner_top(c1: Bool, c2: Bool, +i1: Nat, +i2: Nat, +n: Nat, +m: Nat, x: {Nat.is_le(i1, n) == True{} : Bool}, y: {Nat.is_le(i2, m) == True{} : Bool},
  e1: {Nat.is_eq(i1, n) == c1 : Bool}, e2: {Nat.is_eq(i2, m) == c2 : Bool}, no: {Bool.and(c1, c2) == False{} : Bool}) ->
  {Nat.is_le(1n+Nat.add(i1, i2), Nat.add(n, m)) == True{} : Bool}:
  match c1 c2:
    case False{} _:
      le_mono(1n+i1, n, i2, m, le_ne_lt(i1, n, x, e1), y)
    case True{} False{}:
      %add_succ(i1, i2) : {Nat.is_le(_, Nat.add(n, m)) == True{} : Bool}
      le_mono(i1, n, 1n+i2, m, x, le_ne_lt(i2, m, y, e2))
    case True{} True{}:
      ex_tf({Nat.is_le(1n+Nat.add(i1, i2), Nat.add(n, m)) == True{} : Bool}, no)

def corner_low(c1: Bool, c2: Bool, +i1: Nat, +i2: Nat, +n: Nat, +m: Nat, x: {Nat.is_le(i1, n) == True{} : Bool}, y: {Nat.is_le(i2, m) == True{} : Bool},
  e1: {Nat.is_eq(i1, 0n) == c1 : Bool}, e2: {Nat.is_eq(i2, 0n) == c2 : Bool}, no: {Bool.and(c1, c2) == False{} : Bool}) ->
  {Nat.is_le(1n+Nat.add(Nat.sub(n, i1), Nat.sub(m, i2)), Nat.add(n, m)) == True{} : Bool}:
  match c1 c2:
    case False{} _:
      le_mono(1n+Nat.sub(n, i1), n, Nat.sub(m, i2), m, sub_lt(n, i1, eq_zero_false(i1, e1), x), sub_le(m, i2))
    case True{} False{}:
      %add_succ(Nat.sub(n, i1), Nat.sub(m, i2)) : {Nat.is_le(_, Nat.add(n, m)) == True{} : Bool}
      le_mono(Nat.sub(n, i1), n, 1n+Nat.sub(m, i2), m, sub_le(n, i1), sub_lt(m, i2, eq_zero_false(i2, e2), y))
    case True{} True{}:
      ex_tf({Nat.is_le(1n+Nat.add(Nat.sub(n, i1), Nat.sub(m, i2)), Nat.add(n, m)) == True{} : Bool}, no)

# List lengths (ids are Nat)
# --------------------------

def take_len(xs: List<&2, Nat>, +i: Nat, h: {Nat.is_le(i, List.length(&2, Nat, xs)) == True{} : Bool}) -> {List.length(&2, Nat, List.take(&2, Nat, xs, i)) == i : Nat}:
  match xs i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      ex_ft({List.length(&2, Nat, List.take(&2, Nat, Nil{}, 1n+p)) == 1n+p : Nat}, h)
    case _ <> t 0n:
      {==}
    case _ <> t 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nat, List.take(&2, Nat, t, p)), p, take_len(t, p, h))

def drop_len(xs: List<&2, Nat>, i: Nat) -> {List.length(&2, Nat, List.drop(&2, Nat, xs, i)) == Nat.sub(List.length(&2, Nat, xs), i) : Nat}:
  match xs i:
    case Nil{} _:
      {==}
    case _ <> t 0n:
      {==}
    case _ <> t 1n+p:
      drop_len(t, p)

def rev_go_len(+xs: List<&2, Nat>, +acc: List<&2, Nat>) ->
  {List.length(&2, Nat, List.reverse.go(&2, Nat, xs, acc)) == Nat.add(List.length(&2, Nat, xs), List.length(&2, Nat, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case +h <> +t:
      Equal.trans(Nat, List.length(&2, Nat, List.reverse.go(&2, Nat, t, h <> acc)), Nat.add(List.length(&2, Nat, t), 1n+List.length(&2, Nat, acc)), 1n+Nat.add(List.length(&2, Nat, t), List.length(&2, Nat, acc)), rev_go_len(t, h <> acc), add_succ(List.length(&2, Nat, t), List.length(&2, Nat, acc)))

def rev_len(+xs: List<&2, Nat>) -> {List.length(&2, Nat, List.reverse(&2, Nat, xs)) == List.length(&2, Nat, xs) : Nat}:
  Equal.trans(Nat, List.length(&2, Nat, List.reverse(&2, Nat, xs)), Nat.add(List.length(&2, Nat, xs), 0n), List.length(&2, Nat, xs), rev_go_len(xs, Nil{}), add_zero(List.length(&2, Nat, xs)))

# compare_fuel_enough
# -------------------

def Good(g: Xd.Go, T: Nat) -> Type:
  match g:
    case Xd.GBox{_, _, _, _, a1, a2, b1, b2, _, _}:
      {Nat.is_le(1n+Nat.add(List.length(&2, Nat, a1), List.length(&2, Nat, b1)), T) == True{} : Bool}
        & {Nat.is_le(1n+Nat.add(List.length(&2, Nat, a2), List.length(&2, Nat, b2)), T) == True{} : Bool}
    case _:
      Unit

def sa(s: Xd.Strip) -> List<&2, Nat>:
  match s:
    case Xd.Strip{a, _, _}:
      a

def sb(s: Xd.Strip) -> List<&2, Nat>:
  match s:
    case Xd.Strip{_, b, _}:
      b

def strip_size(+a: List<&2, Nat>, +b: List<&2, Nat>, +k: Nat, eq: Bool) ->
  {Nat.is_le(Nat.add(List.length(&2, Nat, sa(Xd.strip_h(a, b, k, eq))), List.length(&2, Nat, sb(Xd.strip_h(a, b, k, eq)))), Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b))) == True{} : Bool}:
  match a b:
    case _ <> +t _ <> +u:
      match eq:
        case True{}:
          +lt = List.length(&2, Nat, t)
          +lu = List.length(&2, Nat, u)
          le_trans(Nat.add(List.length(&2, Nat, sa(Xd.strip_h(t, u, Nat.add(k, 1n), Xd.heads_eq(t, u)))), List.length(&2, Nat, sb(Xd.strip_h(t, u, Nat.add(k, 1n), Xd.heads_eq(t, u))))),
            Nat.add(lt, lu), Nat.add(1n+lt, 1n+lu),
            strip_size(t, u, Nat.add(k, 1n), Xd.heads_eq(t, u)),
            le_mono(lt, 1n+lt, lu, 1n+lu, le_step(lt, lt, le_refl(lt)), le_step(lu, lu, le_refl(lu))))
        case False{}:
          le_refl(Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)))
    case Nil{} _:
      le_refl(Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)))
    case _ <> _ Nil{}:
      le_refl(Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)))

def take_cast(+a: List<&2, Nat>, +b: List<&2, Nat>, +i1: Nat, +i2: Nat, +T: Nat,
  x: {Nat.is_le(i1, List.length(&2, Nat, a)) == True{} : Bool}, y: {Nat.is_le(i2, List.length(&2, Nat, b)) == True{} : Bool},
  top: {Nat.is_le(1n+Nat.add(i1, i2), Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b))) == True{} : Bool},
  h: {Nat.is_le(Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)), T) == True{} : Bool}) ->
  {Nat.is_le(1n+Nat.add(List.length(&2, Nat, List.take(&2, Nat, a, i1)), List.length(&2, Nat, List.take(&2, Nat, b, i2))), T) == True{} : Bool}:
  %sy(Nat, List.length(&2, Nat, List.take(&2, Nat, a, i1)), i1, take_len(a, i1, x)) : {Nat.is_le(1n+Nat.add(_, List.length(&2, Nat, List.take(&2, Nat, b, i2))), T) == True{} : Bool}
  %sy(Nat, List.length(&2, Nat, List.take(&2, Nat, b, i2)), i2, take_len(b, i2, y)) : {Nat.is_le(1n+Nat.add(i1, _), T) == True{} : Bool}
  le_trans(1n+Nat.add(i1, i2), Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)), T, top, h)

def drop_cast(+a: List<&2, Nat>, +b: List<&2, Nat>, +i1: Nat, +i2: Nat, +T: Nat,
  low: {Nat.is_le(1n+Nat.add(Nat.sub(List.length(&2, Nat, a), i1), Nat.sub(List.length(&2, Nat, b), i2)), Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b))) == True{} : Bool},
  h: {Nat.is_le(Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)), T) == True{} : Bool}) ->
  {Nat.is_le(1n+Nat.add(List.length(&2, Nat, List.drop(&2, Nat, a, i1)), List.length(&2, Nat, List.drop(&2, Nat, b, i2))), T) == True{} : Bool}:
  %sy(Nat, List.length(&2, Nat, List.drop(&2, Nat, a, i1)), Nat.sub(List.length(&2, Nat, a), i1), drop_len(a, i1)) : {Nat.is_le(1n+Nat.add(_, List.length(&2, Nat, List.drop(&2, Nat, b, i2))), T) == True{} : Bool}
  %sy(Nat, List.length(&2, Nat, List.drop(&2, Nat, b, i2)), Nat.sub(List.length(&2, Nat, b), i2), drop_len(b, i2)) : {Nat.is_le(1n+Nat.add(Nat.sub(List.length(&2, Nat, a), i1), _), T) == True{} : Bool}
  le_trans(1n+Nat.add(Nat.sub(List.length(&2, Nat, a), i1), Nat.sub(List.length(&2, Nat, b), i2)), Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)), T, low, h)

def box_fin(bad: Bool, +i1: Nat, +i2: Nat, +k: Nat, +j: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>, +T: Nat, lo: Bool, hi: Bool,
  +h: {Nat.is_le(Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)), T) == True{} : Bool},
  +eb: {Bool.or(Bool.or(Bool.or(Nat.is_gt(i1, List.length(&2, Nat, a)), Nat.is_gt(i2, List.length(&2, Nat, b))), Bool.and(Nat.is_eq(i1, 0n), Nat.is_eq(i2, 0n))), Bool.and(Nat.is_eq(i1, List.length(&2, Nat, a)), Nat.is_eq(i2, List.length(&2, Nat, b)))) == bad : Bool}) ->
  Good(Xd.prep.box.fin(bad, k, j, List.length(&2, Nat, a), List.length(&2, Nat, b), a, b, i1, i2, lo, hi), T):
  match bad:
    case True{}:
      Unit{}
    case False{}:
      +n = List.length(&2, Nat, a)
      +m = List.length(&2, Nat, b)
      +cA = Nat.is_gt(i1, n)
      +cB = Nat.is_gt(i2, m)
      +cC = Bool.and(Nat.is_eq(i1, 0n), Nat.is_eq(i2, 0n))
      +cD = Bool.and(Nat.is_eq(i1, n), Nat.is_eq(i2, m))
      +e3 = or_false_l(Bool.or(Bool.or(cA, cB), cC), cD, eb)
      +e2 = or_false_l(Bool.or(cA, cB), cC, e3)
      +x = gt_false_le(i1, n, or_false_l(cA, cB, e2))
      +y = gt_false_le(i2, m, or_false_r(cA, cB, e2))
      +top = corner_top(Nat.is_eq(i1, n), Nat.is_eq(i2, m), i1, i2, n, m, x, y, {==}, {==}, or_false_r(Bool.or(Bool.or(cA, cB), cC), cD, eb))
      +low = corner_low(Nat.is_eq(i1, 0n), Nat.is_eq(i2, 0n), i1, i2, n, m, x, y, {==}, {==}, or_false_r(Bool.or(cA, cB), cC, e3))
      (take_cast(a, b, i1, i2, T, x, y, top, h), drop_cast(a, b, i1, i2, T, low, h))

def box_good(s: Xd.Spl, +k: Nat, +j: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>, +T: Nat,
  +h: {Nat.is_le(Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)), T) == True{} : Bool}) ->
  Good(Xd.prep.box(k, j, List.length(&2, Nat, a), List.length(&2, Nat, b), a, b, s), T):
  match s:
    case Xd.Spl{+i1, +i2, lo, hi}:
      box_fin(Bool.or(Bool.or(Bool.or(Nat.is_gt(i1, List.length(&2, Nat, a)), Nat.is_gt(i2, List.length(&2, Nat, b))), Bool.and(Nat.is_eq(i1, 0n), Nat.is_eq(i2, 0n))), Bool.and(Nat.is_eq(i1, List.length(&2, Nat, a)), Nat.is_eq(i2, List.length(&2, Nat, b)))), i1, i2, k, j, a, b, T, lo, hi, h, {==})

def mid_good(+a: List<&2, Nat>, +b: List<&2, Nat>, +mn: Bool, +mx: Nat, +k: Nat, +j: Nat, +T: Nat,
  +h: {Nat.is_le(Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)), T) == True{} : Bool}) ->
  Good(Xd.prep.mid(mn, mx, k, j, a, b), T):
  match a b:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} _ <> _:
      Unit{}
    case _ <> _ Nil{}:
      Unit{}
    case _ <> _ _ <> _:
      box_good(Xd.split(mn, mx, a, b, List.length(&2, Nat, a), List.length(&2, Nat, b)), k, j, a, b, T, h)

def rev_two(+ra: List<&2, Nat>, +rb: List<&2, Nat>, +T: Nat, h: {Nat.is_le(Nat.add(List.length(&2, Nat, ra), List.length(&2, Nat, rb)), T) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(List.length(&2, Nat, List.reverse(&2, Nat, ra)), List.length(&2, Nat, List.reverse(&2, Nat, rb))), T) == True{} : Bool}:
  %sy(Nat, List.length(&2, Nat, List.reverse(&2, Nat, ra)), List.length(&2, Nat, ra), rev_len(ra)) : {Nat.is_le(Nat.add(_, List.length(&2, Nat, List.reverse(&2, Nat, rb))), T) == True{} : Bool}
  %sy(Nat, List.length(&2, Nat, List.reverse(&2, Nat, rb)), List.length(&2, Nat, rb), rev_len(rb)) : {Nat.is_le(Nat.add(List.length(&2, Nat, ra), _), T) == True{} : Bool}
  h

def rev_two_inv(+a: List<&2, Nat>, +b: List<&2, Nat>, +T: Nat, h: {Nat.is_le(Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)), T) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(List.length(&2, Nat, List.reverse(&2, Nat, a)), List.length(&2, Nat, List.reverse(&2, Nat, b))), T) == True{} : Bool}:
  rev_two(a, b, T, h)

def tail_good(s: Xd.Strip, +mn: Bool, +mx: Nat, +k: Nat, +T: Nat,
  h: {Nat.is_le(Nat.add(List.length(&2, Nat, sa(s)), List.length(&2, Nat, sb(s))), T) == True{} : Bool}) ->
  Good(Xd.prep.tail(mn, mx, k, s), T):
  match s:
    case Xd.Strip{+ra, +rb, +j}:
      mid_good(List.reverse(&2, Nat, ra), List.reverse(&2, Nat, rb), mn, mx, k, j, T, rev_two(ra, rb, T, h))

def head_good(s: Xd.Strip, +mn: Bool, +mx: Nat, +T: Nat,
  h: {Nat.is_le(Nat.add(List.length(&2, Nat, sa(s)), List.length(&2, Nat, sb(s))), T) == True{} : Bool}) ->
  Good(Xd.prep.head(mn, mx, s), T):
  match s:
    case Xd.Strip{+a, +b, +k}:
      +ra = List.reverse(&2, Nat, a)
      +rb = List.reverse(&2, Nat, b)
      tail_good(Xd.strip_h(ra, rb, 0n, Xd.heads_eq(ra, rb)), mn, mx, k, T,
        le_trans(Nat.add(List.length(&2, Nat, sa(Xd.strip_h(ra, rb, 0n, Xd.heads_eq(ra, rb)))), List.length(&2, Nat, sb(Xd.strip_h(ra, rb, 0n, Xd.heads_eq(ra, rb))))),
          Nat.add(List.length(&2, Nat, ra), List.length(&2, Nat, rb)), T,
          strip_size(ra, rb, 0n, Xd.heads_eq(ra, rb)), rev_two_inv(a, b, T, h)))

def prep_good(+mn: Bool, +mx: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>) ->
  Good(Xd.prep(mn, mx, a, b), Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b))):
  head_good(Xd.strip_h(a, b, 0n, Xd.heads_eq(a, b)), mn, mx, Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)), strip_size(a, b, 0n, Xd.heads_eq(a, b)))

def join_bool(o1: Bool, o2: Bool, hx: {o1 == False{} : Bool}, hy: {o2 == False{} : Bool}) -> {Bool.or(o1, o2) == False{} : Bool}:
  match o1 o2:
    case False{} False{}:
      {==}
    case True{} _:
      ex_tf({Bool.or(True{}, o2) == False{} : Bool}, hx)
    case False{} True{}:
      ex_tf({Bool.or(False{}, True{}) == False{} : Bool}, hy)

def join_ok(x: Xd.Run, y: Xd.Run, +k: Nat, +j: Nat, hx: {Spec.ran_out(x) == False{} : Bool}, hy: {Spec.ran_out(y) == False{} : Bool}) ->
  {Spec.ran_out(Xd.run.join(k, j, x, y)) == False{} : Bool}:
  match x y:
    case Xd.Run{Xd.Marks{_, _}, o1, _} Xd.Run{Xd.Marks{_, _}, o2, _}:
      join_bool(o1, o2, hx, hy)

def go_zero(g: Xd.Go, +par: Nat, +mx: Nat, +T: Nat, h: {Nat.is_le(T, 0n) == True{} : Bool}, gd: Good(g, T)) ->
  {Spec.ran_out(Xd.go(0n, 0n, g, par, mx)) == False{} : Bool}:
  match g:
    case Xd.GStart{_, _, _}:
      {==}
    case Xd.GMarks{_, _}:
      {==}
    case Xd.GBad{_, _}:
      {==}
    case Xd.GBox{k, j, n, m, +a1, +a2, +b1, +b2, lo, hi}:
      (x, _) = gd
      ex_ft({Spec.ran_out(Xd.go(0n, 0n, Xd.GBox{k, j, n, m, a1, a2, b1, b2, lo, hi}, par, mx)) == False{} : Bool},
        le_trans(1n+Nat.add(List.length(&2, Nat, a1), List.length(&2, Nat, b1)), T, 0n, x, h))

def go_box(+par: Nat, +p: Nat, +mx: Nat, +k: Nat, +j: Nat, -n: Nat, -m: Nat, +a1: List<&2, Nat>, +a2: List<&2, Nat>, +b1: List<&2, Nat>, +b2: List<&2, Nat>, +lo: Bool, +hi: Bool,
  h1: {Nat.is_le(Nat.add(List.length(&2, Nat, a1), List.length(&2, Nat, b1)), p) == True{} : Bool},
  h2: {Nat.is_le(Nat.add(List.length(&2, Nat, a2), List.length(&2, Nat, b2)), p) == True{} : Bool},
  ih1: @m:Bool -> @x:List<&2, Nat> -> @y:List<&2, Nat> -> @q:Nat -> {Nat.is_le(Nat.add(List.length(&2, Nat, x), List.length(&2, Nat, y)), p) == True{} : Bool} -> {Spec.ran_out(Xd.go(p, 1n, Xd.GStart{m, x, y}, q, mx)) == False{} : Bool},
  ih2: @m:Bool -> @x:List<&2, Nat> -> @y:List<&2, Nat> -> @q:Nat -> {Nat.is_le(Nat.add(List.length(&2, Nat, x), List.length(&2, Nat, y)), p) == True{} : Bool} -> {Spec.ran_out(Xd.go(p, 1n, Xd.GStart{m, x, y}, q, mx)) == False{} : Bool}) ->
  {Spec.ran_out(Xd.go(1n+p, 0n, Xd.GBox{k, j, n, m, a1, a2, b1, b2, lo, hi}, par, mx)) == False{} : Bool}:
  match par:
    case 0n:
      join_ok(Xd.go(p, 1n, Xd.GStart{lo, a1, b1}, 0n, mx), Xd.go(p, 1n, Xd.GStart{hi, a2, b2}, 0n, mx), k, j, ih1(lo, a1, b1, 0n, h1), ih2(hi, a2, b2, 0n, h2))
    case 1n+q:
      join_ok(Xd.go(p, 1n, Xd.GStart{lo, a1, b1}, q, mx), Xd.go(p, 1n, Xd.GStart{hi, a2, b2}, q, mx), k, j, ih1(lo, a1, b1, q, h1), ih2(hi, a2, b2, q, h2))

def go_step(g: Xd.Go, +p: Nat, +par: Nat, +mx: Nat, +T: Nat, +h: {Nat.is_le(T, 1n+p) == True{} : Bool}, gd: Good(g, T),
  ih1: @m:Bool -> @x:List<&2, Nat> -> @y:List<&2, Nat> -> @q:Nat -> {Nat.is_le(Nat.add(List.length(&2, Nat, x), List.length(&2, Nat, y)), p) == True{} : Bool} -> {Spec.ran_out(Xd.go(p, 1n, Xd.GStart{m, x, y}, q, mx)) == False{} : Bool},
  ih2: @m:Bool -> @x:List<&2, Nat> -> @y:List<&2, Nat> -> @q:Nat -> {Nat.is_le(Nat.add(List.length(&2, Nat, x), List.length(&2, Nat, y)), p) == True{} : Bool} -> {Spec.ran_out(Xd.go(p, 1n, Xd.GStart{m, x, y}, q, mx)) == False{} : Bool}) ->
  {Spec.ran_out(Xd.go(1n+p, 0n, g, par, mx)) == False{} : Bool}:
  match g:
    case Xd.GStart{_, _, _}:
      {==}
    case Xd.GMarks{_, _}:
      {==}
    case Xd.GBad{_, _}:
      {==}
    case Xd.GBox{+k, +j, n, m, +a1, +a2, +b1, +b2, +lo, +hi}:
      (x1, x2) = gd
      go_box(par, p, mx, k, j, n, m, a1, a2, b1, b2, lo, hi,
        le_trans(1n+Nat.add(List.length(&2, Nat, a1), List.length(&2, Nat, b1)), T, 1n+p, x1, h),
        le_trans(1n+Nat.add(List.length(&2, Nat, a2), List.length(&2, Nat, b2)), T, 1n+p, x2, h),
        ih1, ih2)

def go_start(+depth: Nat, +mn: Bool, +a: List<&2, Nat>, +b: List<&2, Nat>, +par: Nat, +mx: Nat,
  +h: {Nat.is_le(Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)), depth) == True{} : Bool}) ->
  {Spec.ran_out(Xd.go(depth, 1n, Xd.GStart{mn, a, b}, par, mx)) == False{} : Bool}:
  match depth:
    case 0n:
      go_zero(Xd.prep(mn, mx, a, b), par, mx, Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)), h, prep_good(mn, mx, a, b))
    case 1n+p:
      go_step(Xd.prep(mn, mx, a, b), p, par, mx, Nat.add(List.length(&2, Nat, a), List.length(&2, Nat, b)), h, prep_good(mn, mx, a, b),
        m => x => y => q => hh => go_start(p, m, x, y, q, mx, hh),
        m => x => y => q => hh => go_start(p, m, x, y, q, mx, hh))

def Laws.compare_fuel_enough(m, a, b):
  +ai = Xd.rec_ids(a)
  +bi = Xd.rec_ids(b)
  +n = List.length(&2, Nat, ai)
  +l = List.length(&2, Nat, bi)
  +root = Xd.bogosqrt.go(48n, Nat.add(Nat.add(n, l), 3n), 1n)
  go_start(Nat.add(n, l), m, ai, bi, 6n, Xd.nat_pick(Nat.is_gt(root, 256n), root, 256n), le_refl(Nat.add(n, l)))

def nz_disc(n: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+_:
      Unit

def nz_empty(-p: Nat, e: {1n+p == 0n : Nat}) -> Empty:
  %e : nz_disc(_)
  Unit{}

def zn_empty(-p: Nat, e: {0n == 1n+p : Nat}) -> Empty:
  nz_empty(p, Equal.sym(Nat, 0n, 1n+p, e))

def nat_pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def succ_inj(+a: Nat, +b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, n => nat_pred(n), 1n+a, 1n+b, e)


# compare_aligned
# ---------------
# um is Spec.unmarked over plain ids. Al says that two flag lists fit two
# files and leave the same unchanged lines.

def add1(+k: Nat) -> {Nat.add(k, 1n) == 1n+k : Nat}:
  Equal.trans(Nat, Nat.add(k, 1n), 1n+Nat.add(k, 0n), 1n+k, add_succ(k, 0n), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(k, 0n), k, add_zero(k)))

def nat_eq(+a: Nat, +b: Nat, e: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      ex_ft({0n == 1n+q : Nat}, e)
    case 1n+p 0n:
      ex_ft({1n+p == 0n : Nat}, e)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, x => 1n+x, p, q, nat_eq(p, q, e))

def is_eq_refl(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      is_eq_refl(p)

def um(xs: List<&2, Nat>, mask: List<&2, Bool>) -> List<&2, Nat>:
  match xs mask:
    case Nil{} _:
      Nil{}
    case _ <> _ Nil{}:
      Nil{}
    case x <> t False{} <> r:
      x <> um(t, r)
    case _ <> t True{} <> r:
      um(t, r)

def Al(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +a: List<&2, Nat>, +b: List<&2, Nat>) -> Type:
  {List.length(&2, Bool, ma) == List.length(&2, Nat, a) : Nat} & ({List.length(&2, Bool, mb) == List.length(&2, Nat, b) : Nat} & {um(a, ma) == um(b, mb) : List<&2, Nat>})

def AlM(m: Xd.Marks, +a: List<&2, Nat>, +b: List<&2, Nat>) -> Type:
  match m:
    case Xd.Marks{+x, +y}:
      Al(x, y, a, b)

def len_app(+x: List<&2, Nat>, y: List<&2, Nat>) -> {List.length(&2, Nat, List.append(&2, Nat, x, y)) == Nat.add(List.length(&2, Nat, x), List.length(&2, Nat, y)) : Nat}:
  match x:
    case Nil{}:
      {==}
    case h <> t:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nat, List.append(&2, Nat, t, y)), Nat.add(List.length(&2, Nat, t), List.length(&2, Nat, y)), len_app(t, y))

def lenb_app(+x: List<&2, Bool>, y: List<&2, Bool>) -> {List.length(&2, Bool, List.append(&2, Bool, x, y)) == Nat.add(List.length(&2, Bool, x), List.length(&2, Bool, y)) : Nat}:
  match x:
    case Nil{}:
      {==}
    case h <> t:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, List.append(&2, Bool, t, y)), Nat.add(List.length(&2, Bool, t), List.length(&2, Bool, y)), lenb_app(t, y))

def lenb_rep(+n: Nat, +f: Bool, +acc: List<&2, Bool>) -> {List.length(&2, Bool, Xd.repeat(n, f, acc)) == Nat.add(n, List.length(&2, Bool, acc)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, List.length(&2, Bool, Xd.repeat(p, f, f <> acc)), Nat.add(p, 1n+List.length(&2, Bool, acc)), 1n+Nat.add(p, List.length(&2, Bool, acc)), lenb_rep(p, f, f <> acc), add_succ(p, List.length(&2, Bool, acc)))

def rep_cons(+p: Nat, +f: Bool, +acc: List<&2, Bool>) -> {Xd.repeat(p, f, f <> acc) == f <> Xd.repeat(p, f, acc) : List<&2, Bool>}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      rep_cons(q, f, f <> acc)

def um_prefix(+P: List<&2, Nat>, +mask: List<&2, Bool>, +l: List<&2, Nat>) -> {um(List.append(&2, Nat, P, l), Xd.repeat(List.length(&2, Nat, P), False{}, mask)) == List.append(&2, Nat, P, um(l, mask)) : List<&2, Nat>}:
  match P:
    case Nil{}:
      {==}
    case +x <> +t:
      %sy(List<&2, Bool>, Xd.repeat(List.length(&2, Nat, t), False{}, False{} <> mask), False{} <> Xd.repeat(List.length(&2, Nat, t), False{}, mask), rep_cons(List.length(&2, Nat, t), False{}, mask)) : {um(x <> List.append(&2, Nat, t, l), _) == x <> List.append(&2, Nat, t, um(l, mask)) : List<&2, Nat>}
      Equal.cong(List<&2, Nat>, List<&2, Nat>, y => x <> y, um(List.append(&2, Nat, t, l), Xd.repeat(List.length(&2, Nat, t), False{}, mask)), List.append(&2, Nat, t, um(l, mask)), um_prefix(t, mask, l))

def um_app(+l1: List<&2, Nat>, +m1: List<&2, Bool>, +l2: List<&2, Nat>, +m2: List<&2, Bool>, h: {List.length(&2, Bool, m1) == List.length(&2, Nat, l1) : Nat}) ->
  {um(List.append(&2, Nat, l1, l2), List.append(&2, Bool, m1, m2)) == List.append(&2, Nat, um(l1, m1), um(l2, m2)) : List<&2, Nat>}:
  match l1 m1:
    case Nil{} Nil{}:
      {==}
    case Nil{} _ <> ys:
      absurd({um(l2, List.append(&2, Bool, m1, m2)) == um(l2, m2) : List<&2, Nat>}, nz_empty(List.length(&2, Bool, ys), h))
    case _ <> t Nil{}:
      absurd({um(List.append(&2, Nat, l1, l2), m2) == List.append(&2, Nat, um(l1, Nil{}), um(l2, m2)) : List<&2, Nat>}, zn_empty(List.length(&2, Nat, t), h))
    case +x <> +t False{} <> +r:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, y => x <> y, um(List.append(&2, Nat, t, l2), List.append(&2, Bool, r, m2)), List.append(&2, Nat, um(t, r), um(l2, m2)), um_app(t, r, l2, m2, succ_inj(List.length(&2, Bool, r), List.length(&2, Nat, t), h)))
    case _ <> +t True{} <> +r:
      um_app(t, r, l2, m2, succ_inj(List.length(&2, Bool, r), List.length(&2, Nat, t), h))

def um_all(+Q: List<&2, Nat>) -> {um(Q, Xd.repeat(List.length(&2, Nat, Q), False{}, Nil{})) == Q : List<&2, Nat>}:
  Equal.trans(List<&2, Nat>, um(Q, Xd.repeat(List.length(&2, Nat, Q), False{}, Nil{})), um(List.append(&2, Nat, Q, Nil{}), Xd.repeat(List.length(&2, Nat, Q), False{}, Nil{})), Q,
    Equal.cong(List<&2, Nat>, List<&2, Nat>, z => um(z, Xd.repeat(List.length(&2, Nat, Q), False{}, Nil{})), Q, List.append(&2, Nat, Q, Nil{}), sy(List<&2, Nat>, List.append(&2, Nat, Q, Nil{}), Q, app_nil(&2, Nat, Q))),
    Equal.trans(List<&2, Nat>, um(List.append(&2, Nat, Q, Nil{}), Xd.repeat(List.length(&2, Nat, Q), False{}, Nil{})), List.append(&2, Nat, Q, um(Nil{}, Nil{})), Q, um_prefix(Q, Nil{}, Nil{}), app_nil(&2, Nat, Q)))

def um_true(+m: List<&2, Nat>) -> {um(m, Xd.repeat(List.length(&2, Nat, m), True{}, Nil{})) == Nil{} : List<&2, Nat>}:
  match m:
    case Nil{}:
      {==}
    case _ <> +t:
      %sy(List<&2, Bool>, Xd.repeat(List.length(&2, Nat, t), True{}, True{} <> Nil{}), True{} <> Xd.repeat(List.length(&2, Nat, t), True{}, Nil{}), rep_cons(List.length(&2, Nat, t), True{}, Nil{})) : {um(m, _) == Nil{} : List<&2, Nat>}
      um_true(t)

def wrap_um(+P: List<&2, Nat>, +l: List<&2, Nat>, +x: List<&2, Bool>, +Q: List<&2, Nat>, h: {List.length(&2, Bool, x) == List.length(&2, Nat, l) : Nat}) ->
  {um(List.append(&2, Nat, P, List.append(&2, Nat, l, Q)), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), x)) == List.append(&2, Nat, P, List.append(&2, Nat, um(l, x), Q)) : List<&2, Nat>}:
  Equal.trans(List<&2, Nat>, um(List.append(&2, Nat, P, List.append(&2, Nat, l, Q)), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), x)), List.append(&2, Nat, P, um(List.append(&2, Nat, l, Q), List.append(&2, Bool, x, Xd.repeat(List.length(&2, Nat, Q), False{}, Nil{})))), List.append(&2, Nat, P, List.append(&2, Nat, um(l, x), Q)),
    um_prefix(P, List.append(&2, Bool, x, Xd.repeat(List.length(&2, Nat, Q), False{}, Nil{})), List.append(&2, Nat, l, Q)),
    Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, P, z), um(List.append(&2, Nat, l, Q), List.append(&2, Bool, x, Xd.repeat(List.length(&2, Nat, Q), False{}, Nil{}))), List.append(&2, Nat, um(l, x), Q),
      Equal.trans(List<&2, Nat>, um(List.append(&2, Nat, l, Q), List.append(&2, Bool, x, Xd.repeat(List.length(&2, Nat, Q), False{}, Nil{}))), List.append(&2, Nat, um(l, x), um(Q, Xd.repeat(List.length(&2, Nat, Q), False{}, Nil{}))), List.append(&2, Nat, um(l, x), Q),
        um_app(l, x, Q, Xd.repeat(List.length(&2, Nat, Q), False{}, Nil{}), h),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, um(l, x), z), um(Q, Xd.repeat(List.length(&2, Nat, Q), False{}, Nil{})), Q, um_all(Q)))))

def app_assocN(+xs: List<&2, Nat>, ys: List<&2, Nat>, zs: List<&2, Nat>) -> {List.append(&2, Nat, List.append(&2, Nat, xs, ys), zs) == List.append(&2, Nat, xs, List.append(&2, Nat, ys, zs)) : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, x => h <> x, List.append(&2, Nat, List.append(&2, Nat, t, ys), zs), List.append(&2, Nat, t, List.append(&2, Nat, ys, zs)), app_assocN(t, ys, zs))

def rev_go(+xs: List<&2, Nat>, +acc: List<&2, Nat>) -> {List.reverse.go(&2, Nat, xs, acc) == List.append(&2, Nat, List.reverse(&2, Nat, xs), acc) : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case +h <> +t:
      Equal.trans(List<&2, Nat>, List.reverse.go(&2, Nat, t, h <> acc), List.append(&2, Nat, List.reverse(&2, Nat, t), h <> acc), List.append(&2, Nat, List.reverse(&2, Nat, h <> t), acc),
        rev_go(t, h <> acc),
        Equal.trans(List<&2, Nat>, List.append(&2, Nat, List.reverse(&2, Nat, t), h <> acc), List.append(&2, Nat, List.append(&2, Nat, List.reverse(&2, Nat, t), [h]), acc), List.append(&2, Nat, List.reverse(&2, Nat, h <> t), acc),
          sy(List<&2, Nat>, List.append(&2, Nat, List.append(&2, Nat, List.reverse(&2, Nat, t), [h]), acc), List.append(&2, Nat, List.reverse(&2, Nat, t), h <> acc), app_assocN(List.reverse(&2, Nat, t), [h], acc)),
          Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, z, acc), List.append(&2, Nat, List.reverse(&2, Nat, t), [h]), List.reverse(&2, Nat, h <> t), sy(List<&2, Nat>, List.reverse(&2, Nat, h <> t), List.append(&2, Nat, List.reverse(&2, Nat, t), [h]), rev_go(t, [h])))))

def rev_app(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> {List.reverse(&2, Nat, List.append(&2, Nat, xs, ys)) == List.append(&2, Nat, List.reverse(&2, Nat, ys), List.reverse(&2, Nat, xs)) : List<&2, Nat>}:
  match xs:
    case Nil{}:
      sy(List<&2, Nat>, List.append(&2, Nat, List.reverse(&2, Nat, ys), Nil{}), List.reverse(&2, Nat, ys), app_nil(&2, Nat, List.reverse(&2, Nat, ys)))
    case +h <> +t:
      Equal.trans(List<&2, Nat>, List.reverse(&2, Nat, List.append(&2, Nat, h <> t, ys)), List.append(&2, Nat, List.reverse(&2, Nat, List.append(&2, Nat, t, ys)), [h]), List.append(&2, Nat, List.reverse(&2, Nat, ys), List.reverse(&2, Nat, h <> t)),
        rev_go(List.append(&2, Nat, t, ys), [h]),
        Equal.trans(List<&2, Nat>, List.append(&2, Nat, List.reverse(&2, Nat, List.append(&2, Nat, t, ys)), [h]), List.append(&2, Nat, List.append(&2, Nat, List.reverse(&2, Nat, ys), List.reverse(&2, Nat, t)), [h]), List.append(&2, Nat, List.reverse(&2, Nat, ys), List.reverse(&2, Nat, h <> t)),
          Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, z, [h]), List.reverse(&2, Nat, List.append(&2, Nat, t, ys)), List.append(&2, Nat, List.reverse(&2, Nat, ys), List.reverse(&2, Nat, t)), rev_app(t, ys)),
          Equal.trans(List<&2, Nat>, List.append(&2, Nat, List.append(&2, Nat, List.reverse(&2, Nat, ys), List.reverse(&2, Nat, t)), [h]), List.append(&2, Nat, List.reverse(&2, Nat, ys), List.append(&2, Nat, List.reverse(&2, Nat, t), [h])), List.append(&2, Nat, List.reverse(&2, Nat, ys), List.reverse(&2, Nat, h <> t)),
            app_assocN(List.reverse(&2, Nat, ys), List.reverse(&2, Nat, t), [h]),
            Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, List.reverse(&2, Nat, ys), z), List.append(&2, Nat, List.reverse(&2, Nat, t), [h]), List.reverse(&2, Nat, h <> t), sy(List<&2, Nat>, List.reverse(&2, Nat, h <> t), List.append(&2, Nat, List.reverse(&2, Nat, t), [h]), rev_go(t, [h]))))))

def rev_rev(+xs: List<&2, Nat>) -> {List.reverse(&2, Nat, List.reverse(&2, Nat, xs)) == xs : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case +h <> +t:
      Equal.trans(List<&2, Nat>, List.reverse(&2, Nat, List.reverse(&2, Nat, h <> t)), List.reverse(&2, Nat, List.append(&2, Nat, List.reverse(&2, Nat, t), [h])), h <> t,
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.reverse(&2, Nat, z), List.reverse(&2, Nat, h <> t), List.append(&2, Nat, List.reverse(&2, Nat, t), [h]), rev_go(t, [h])),
        Equal.trans(List<&2, Nat>, List.reverse(&2, Nat, List.append(&2, Nat, List.reverse(&2, Nat, t), [h])), List.append(&2, Nat, List.reverse(&2, Nat, [h]), List.reverse(&2, Nat, List.reverse(&2, Nat, t))), h <> t,
          rev_app(List.reverse(&2, Nat, t), [h]),
          Equal.cong(List<&2, Nat>, List<&2, Nat>, z => h <> z, List.reverse(&2, Nat, List.reverse(&2, Nat, t)), t, rev_rev(t))))

def take_drop(xs: List<&2, Nat>, +n: Nat) -> {List.append(&2, Nat, List.take(&2, Nat, xs, n), List.drop(&2, Nat, xs, n)) == xs : List<&2, Nat>}:
  match xs n:
    case Nil{} _:
      {==}
    case h <> t 0n:
      {==}
    case h <> t 1n+p:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => h <> z, List.append(&2, Nat, List.take(&2, Nat, t, p), List.drop(&2, Nat, t, p)), t, take_drop(t, p))

def wrap_len(+k: Nat, +j: Nat, +x: List<&2, Bool>) -> {List.length(&2, Bool, Xd.wrap(k, j, x)) == Nat.add(k, Nat.add(List.length(&2, Bool, x), j)) : Nat}:
  %sy(Nat, List.length(&2, Bool, Xd.wrap(k, j, x)), Nat.add(k, List.length(&2, Bool, List.append(&2, Bool, x, Xd.repeat(j, False{}, Nil{})))), lenb_rep(k, False{}, List.append(&2, Bool, x, Xd.repeat(j, False{}, Nil{})))) : {_ == Nat.add(k, Nat.add(List.length(&2, Bool, x), j)) : Nat}
  %sy(Nat, List.length(&2, Bool, List.append(&2, Bool, x, Xd.repeat(j, False{}, Nil{}))), Nat.add(List.length(&2, Bool, x), List.length(&2, Bool, Xd.repeat(j, False{}, Nil{}))), lenb_app(x, Xd.repeat(j, False{}, Nil{}))) : {Nat.add(k, _) == Nat.add(k, Nat.add(List.length(&2, Bool, x), j)) : Nat}
  %sy(Nat, List.length(&2, Bool, Xd.repeat(j, False{}, Nil{})), Nat.add(j, 0n), lenb_rep(j, False{}, Nil{})) : {Nat.add(k, Nat.add(List.length(&2, Bool, x), _)) == Nat.add(k, Nat.add(List.length(&2, Bool, x), j)) : Nat}
  %sy(Nat, Nat.add(j, 0n), j, add_zero(j)) : {Nat.add(k, Nat.add(List.length(&2, Bool, x), _)) == Nat.add(k, Nat.add(List.length(&2, Bool, x), j)) : Nat}
  {==}

def lenfit2(+P: List<&2, Nat>, +Q: List<&2, Nat>, +l: List<&2, Nat>, +x: List<&2, Bool>, e: {List.length(&2, Bool, x) == List.length(&2, Nat, l) : Nat}) ->
  {Nat.add(List.length(&2, Nat, P), Nat.add(List.length(&2, Bool, x), List.length(&2, Nat, Q))) == List.length(&2, Nat, List.append(&2, Nat, P, List.append(&2, Nat, l, Q))) : Nat}:
  %sy(Nat, List.length(&2, Nat, List.append(&2, Nat, P, List.append(&2, Nat, l, Q))), Nat.add(List.length(&2, Nat, P), List.length(&2, Nat, List.append(&2, Nat, l, Q))), len_app(P, List.append(&2, Nat, l, Q))) : {Nat.add(List.length(&2, Nat, P), Nat.add(List.length(&2, Bool, x), List.length(&2, Nat, Q))) == _ : Nat}
  %sy(Nat, List.length(&2, Nat, List.append(&2, Nat, l, Q)), Nat.add(List.length(&2, Nat, l), List.length(&2, Nat, Q)), len_app(l, Q)) : {Nat.add(List.length(&2, Nat, P), Nat.add(List.length(&2, Bool, x), List.length(&2, Nat, Q))) == Nat.add(List.length(&2, Nat, P), _) : Nat}
  %e : {Nat.add(List.length(&2, Nat, P), Nat.add(List.length(&2, Bool, x), List.length(&2, Nat, Q))) == Nat.add(List.length(&2, Nat, P), Nat.add(_, List.length(&2, Nat, Q))) : Nat}
  {==}

def lenfit(+P: List<&2, Nat>, +Q: List<&2, Nat>, +l: List<&2, Nat>, +x: List<&2, Bool>, e: {List.length(&2, Bool, x) == List.length(&2, Nat, l) : Nat}) -> {List.length(&2, Bool, Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), x)) == List.length(&2, Nat, List.append(&2, Nat, P, List.append(&2, Nat, l, Q))) : Nat}:
  Equal.trans(Nat, List.length(&2, Bool, Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), x)), Nat.add(List.length(&2, Nat, P), Nat.add(List.length(&2, Bool, x), List.length(&2, Nat, Q))), List.length(&2, Nat, List.append(&2, Nat, P, List.append(&2, Nat, l, Q))),
    wrap_len(List.length(&2, Nat, P), List.length(&2, Nat, Q), x), lenfit2(P, Q, l, x, e))

def al_wrap.go(+P: List<&2, Nat>, +Q: List<&2, Nat>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +x: List<&2, Bool>, +y: List<&2, Bool>, +e1: {List.length(&2, Bool, x) == List.length(&2, Nat, l1) : Nat}, +e2: {List.length(&2, Bool, y) == List.length(&2, Nat, l2) : Nat}, +e3: {um(l1, x) == um(l2, y) : List<&2, Nat>}) ->
  Al(Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), x), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), y), List.append(&2, Nat, P, List.append(&2, Nat, l1, Q)), List.append(&2, Nat, P, List.append(&2, Nat, l2, Q))):
  (lenfit(P, Q, l1, x, e1), (lenfit(P, Q, l2, y, e2),
    Equal.trans(List<&2, Nat>, um(List.append(&2, Nat, P, List.append(&2, Nat, l1, Q)), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), x)), List.append(&2, Nat, P, List.append(&2, Nat, um(l1, x), Q)), um(List.append(&2, Nat, P, List.append(&2, Nat, l2, Q)), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), y)),
      wrap_um(P, l1, x, Q, e1),
      Equal.trans(List<&2, Nat>, List.append(&2, Nat, P, List.append(&2, Nat, um(l1, x), Q)), List.append(&2, Nat, P, List.append(&2, Nat, um(l2, y), Q)), um(List.append(&2, Nat, P, List.append(&2, Nat, l2, Q)), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), y)),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, P, List.append(&2, Nat, z, Q)), um(l1, x), um(l2, y), e3),
        sy(List<&2, Nat>, um(List.append(&2, Nat, P, List.append(&2, Nat, l2, Q)), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), y)), List.append(&2, Nat, P, List.append(&2, Nat, um(l2, y), Q)), wrap_um(P, l2, y, Q, e2))))))

def al_wrap(+P: List<&2, Nat>, +Q: List<&2, Nat>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +x: List<&2, Bool>, +y: List<&2, Bool>, al: Al(x, y, l1, l2)) ->
  Al(Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), x), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), y), List.append(&2, Nat, P, List.append(&2, Nat, l1, Q)), List.append(&2, Nat, P, List.append(&2, Nat, l2, Q))):
  match al:
    case (e1, (e2, e3)):
      al_wrap.go(P, Q, l1, l2, x, y, e1, e2, e3)

def al_base(+m1: List<&2, Nat>, +m2: List<&2, Nat>) -> Al(Xd.repeat(List.length(&2, Nat, m1), True{}, Nil{}), Xd.repeat(List.length(&2, Nat, m2), True{}, Nil{}), m1, m2):
  (Equal.trans(Nat, List.length(&2, Bool, Xd.repeat(List.length(&2, Nat, m1), True{}, Nil{})), Nat.add(List.length(&2, Nat, m1), 0n), List.length(&2, Nat, m1), lenb_rep(List.length(&2, Nat, m1), True{}, Nil{}), add_zero(List.length(&2, Nat, m1))),
    (Equal.trans(Nat, List.length(&2, Bool, Xd.repeat(List.length(&2, Nat, m2), True{}, Nil{})), Nat.add(List.length(&2, Nat, m2), 0n), List.length(&2, Nat, m2), lenb_rep(List.length(&2, Nat, m2), True{}, Nil{}), add_zero(List.length(&2, Nat, m2))),
      Equal.trans(List<&2, Nat>, um(m1, Xd.repeat(List.length(&2, Nat, m1), True{}, Nil{})), Nil{}, um(m2, Xd.repeat(List.length(&2, Nat, m2), True{}, Nil{})), um_true(m1), sy(List<&2, Nat>, um(m2, Xd.repeat(List.length(&2, Nat, m2), True{}, Nil{})), Nil{}, um_true(m2)))))

def al_all(+P: List<&2, Nat>, +Q: List<&2, Nat>, +m1: List<&2, Nat>, +m2: List<&2, Nat>) -> Al(Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), Xd.repeat(List.length(&2, Nat, m1), True{}, Nil{})), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), Xd.repeat(List.length(&2, Nat, m2), True{}, Nil{})), List.append(&2, Nat, P, List.append(&2, Nat, m1, Q)), List.append(&2, Nat, P, List.append(&2, Nat, m2, Q))):
  al_wrap(P, Q, m1, m2, Xd.repeat(List.length(&2, Nat, m1), True{}, Nil{}), Xd.repeat(List.length(&2, Nat, m2), True{}, Nil{}), al_base(m1, m2))

def add2_fit(+x: Nat, +y: Nat, +a1: List<&2, Nat>, +a2: List<&2, Nat>, e1: {x == List.length(&2, Nat, a1) : Nat}, e2: {y == List.length(&2, Nat, a2) : Nat}) ->
  {Nat.add(x, y) == List.length(&2, Nat, List.append(&2, Nat, a1, a2)) : Nat}:
  %sy(Nat, List.length(&2, Nat, List.append(&2, Nat, a1, a2)), Nat.add(List.length(&2, Nat, a1), List.length(&2, Nat, a2)), len_app(a1, a2)) : {Nat.add(x, y) == _ : Nat}
  %e1 : {Nat.add(x, y) == Nat.add(_, List.length(&2, Nat, a2)) : Nat}
  %e2 : {Nat.add(x, y) == Nat.add(x, _) : Nat}
  {==}

def app_cong2(+a: List<&2, Nat>, +b: List<&2, Nat>, +c: List<&2, Nat>, +d: List<&2, Nat>, e1: {a == b : List<&2, Nat>}, e2: {c == d : List<&2, Nat>}) ->
  {List.append(&2, Nat, a, c) == List.append(&2, Nat, b, d) : List<&2, Nat>}:
  %e1 : {List.append(&2, Nat, a, c) == List.append(&2, Nat, _, d) : List<&2, Nat>}
  %e2 : {List.append(&2, Nat, a, c) == List.append(&2, Nat, a, _) : List<&2, Nat>}
  {==}

def al_app.go(+u1: List<&2, Bool>, +v1: List<&2, Bool>, +a1: List<&2, Nat>, +b1: List<&2, Nat>, +u2: List<&2, Bool>, +v2: List<&2, Bool>, +a2: List<&2, Nat>, +b2: List<&2, Nat>,
  +e1: {List.length(&2, Bool, u1) == List.length(&2, Nat, a1) : Nat}, +e2: {List.length(&2, Bool, v1) == List.length(&2, Nat, b1) : Nat}, +e3: {um(a1, u1) == um(b1, v1) : List<&2, Nat>},
  +f1: {List.length(&2, Bool, u2) == List.length(&2, Nat, a2) : Nat}, +f2: {List.length(&2, Bool, v2) == List.length(&2, Nat, b2) : Nat}, +f3: {um(a2, u2) == um(b2, v2) : List<&2, Nat>}) ->
  Al(List.append(&2, Bool, u1, u2), List.append(&2, Bool, v1, v2), List.append(&2, Nat, a1, a2), List.append(&2, Nat, b1, b2)):
  (Equal.trans(Nat, List.length(&2, Bool, List.append(&2, Bool, u1, u2)), Nat.add(List.length(&2, Bool, u1), List.length(&2, Bool, u2)), List.length(&2, Nat, List.append(&2, Nat, a1, a2)), lenb_app(u1, u2), add2_fit(List.length(&2, Bool, u1), List.length(&2, Bool, u2), a1, a2, e1, f1)),
    (Equal.trans(Nat, List.length(&2, Bool, List.append(&2, Bool, v1, v2)), Nat.add(List.length(&2, Bool, v1), List.length(&2, Bool, v2)), List.length(&2, Nat, List.append(&2, Nat, b1, b2)), lenb_app(v1, v2), add2_fit(List.length(&2, Bool, v1), List.length(&2, Bool, v2), b1, b2, e2, f2)),
      Equal.trans(List<&2, Nat>, um(List.append(&2, Nat, a1, a2), List.append(&2, Bool, u1, u2)), List.append(&2, Nat, um(a1, u1), um(a2, u2)), um(List.append(&2, Nat, b1, b2), List.append(&2, Bool, v1, v2)),
        um_app(a1, u1, a2, u2, e1),
        Equal.trans(List<&2, Nat>, List.append(&2, Nat, um(a1, u1), um(a2, u2)), List.append(&2, Nat, um(b1, v1), um(b2, v2)), um(List.append(&2, Nat, b1, b2), List.append(&2, Bool, v1, v2)),
          app_cong2(um(a1, u1), um(b1, v1), um(a2, u2), um(b2, v2), e3, f3),
          sy(List<&2, Nat>, um(List.append(&2, Nat, b1, b2), List.append(&2, Bool, v1, v2)), List.append(&2, Nat, um(b1, v1), um(b2, v2)), um_app(b1, v1, b2, v2, e2))))))

def al_app(+u1: List<&2, Bool>, +v1: List<&2, Bool>, +a1: List<&2, Nat>, +b1: List<&2, Nat>, +u2: List<&2, Bool>, +v2: List<&2, Bool>, +a2: List<&2, Nat>, +b2: List<&2, Nat>, i1: Al(u1, v1, a1, b1), i2: Al(u2, v2, a2, b2)) ->
  Al(List.append(&2, Bool, u1, u2), List.append(&2, Bool, v1, v2), List.append(&2, Nat, a1, a2), List.append(&2, Nat, b1, b2)):
  match i1:
    case (e1, (e2, e3)):
      match i2:
        case (f1, (f2, f3)):
          al_app.go(u1, v1, a1, b1, u2, v2, a2, b2, e1, e2, e3, f1, f2, f3)

# what the strips leave behind
# ----------------------------

def spre(+a: List<&2, Nat>, +b: List<&2, Nat>, eq: Bool) -> List<&2, Nat>:
  match a b:
    case Nil{} _:
      Nil{}
    case _ <> _ Nil{}:
      Nil{}
    case x <> t _ <> u:
      match eq:
        case True{}:
          x <> spre(t, u, Xd.heads_eq(t, u))
        case False{}:
          Nil{}

def sk(s: Xd.Strip) -> Nat:
  match s:
    case Xd.Strip{_, _, k}:
      k

def Wit(+a: List<&2, Nat>, +b: List<&2, Nat>, +k: Nat, +eq: Bool) -> Type:
  {a == List.append(&2, Nat, spre(a, b, eq), sa(Xd.strip_h(a, b, k, eq))) : List<&2, Nat>}
    & ({b == List.append(&2, Nat, spre(a, b, eq), sb(Xd.strip_h(a, b, k, eq))) : List<&2, Nat>}
    & {sk(Xd.strip_h(a, b, k, eq)) == Nat.add(List.length(&2, Nat, spre(a, b, eq)), k) : Nat})

def add_ass1(+a: Nat, +k: Nat) -> {Nat.add(a, Nat.add(k, 1n)) == 1n+Nat.add(a, k) : Nat}:
  Equal.trans(Nat, Nat.add(a, Nat.add(k, 1n)), Nat.add(a, 1n+k), 1n+Nat.add(a, k),
    Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(k, 1n), 1n+k, add1(k)),
    add_succ(a, k))

def wit_b(+x: Nat, +y: Nat, +u: List<&2, Nat>, +pp: List<&2, Nat>, +rest: List<&2, Nat>, exy: {x == y : Nat}, e2: {u == List.append(&2, Nat, pp, rest) : List<&2, Nat>}) ->
  {y <> u == x <> List.append(&2, Nat, pp, rest) : List<&2, Nat>}:
  %exy : {_ <> u == x <> List.append(&2, Nat, pp, rest) : List<&2, Nat>}
  Equal.cong(List<&2, Nat>, List<&2, Nat>, z => x <> z, u, List.append(&2, Nat, pp, rest), e2)

def wit_true.go(+x: Nat, +y: Nat, +t: List<&2, Nat>, +u: List<&2, Nat>, +k: Nat, +exy: {x == y : Nat},
  +e1: {t == List.append(&2, Nat, spre(t, u, Xd.heads_eq(t, u)), sa(Xd.strip_h(t, u, Nat.add(k, 1n), Xd.heads_eq(t, u)))) : List<&2, Nat>},
  +e2: {u == List.append(&2, Nat, spre(t, u, Xd.heads_eq(t, u)), sb(Xd.strip_h(t, u, Nat.add(k, 1n), Xd.heads_eq(t, u)))) : List<&2, Nat>},
  +e3: {sk(Xd.strip_h(t, u, Nat.add(k, 1n), Xd.heads_eq(t, u))) == Nat.add(List.length(&2, Nat, spre(t, u, Xd.heads_eq(t, u))), Nat.add(k, 1n)) : Nat}) ->
  Wit(x <> t, y <> u, k, True{}):
  (Equal.cong(List<&2, Nat>, List<&2, Nat>, z => x <> z, t, List.append(&2, Nat, spre(t, u, Xd.heads_eq(t, u)), sa(Xd.strip_h(t, u, Nat.add(k, 1n), Xd.heads_eq(t, u)))), e1),
    (wit_b(x, y, u, spre(t, u, Xd.heads_eq(t, u)), sb(Xd.strip_h(t, u, Nat.add(k, 1n), Xd.heads_eq(t, u))), exy, e2),
      Equal.trans(Nat, sk(Xd.strip_h(t, u, Nat.add(k, 1n), Xd.heads_eq(t, u))), Nat.add(List.length(&2, Nat, spre(t, u, Xd.heads_eq(t, u))), Nat.add(k, 1n)), 1n+Nat.add(List.length(&2, Nat, spre(t, u, Xd.heads_eq(t, u))), k), e3, add_ass1(List.length(&2, Nat, spre(t, u, Xd.heads_eq(t, u))), k))))


def wit_true(+x: Nat, +y: Nat, +t: List<&2, Nat>, +u: List<&2, Nat>, +k: Nat, he: {Nat.is_eq(x, y) == True{} : Bool}, w: Wit(t, u, Nat.add(k, 1n), Xd.heads_eq(t, u))) ->
  Wit(x <> t, y <> u, k, True{}):
  match w:
    case (e1, (e2, e3)):
      wit_true.go(x, y, t, u, k, nat_eq(x, y, he), e1, e2, e3)

def strip_wit(+a: List<&2, Nat>, +b: List<&2, Nat>, +k: Nat, +eq: Bool, he: {Xd.heads_eq(a, b) == eq : Bool}) -> Wit(a, b, k, eq):
  match a b:
    case Nil{} _:
      ({==}, ({==}, {==}))
    case _ <> _ Nil{}:
      ({==}, ({==}, {==}))
    case +x <> +t +y <> +u:
      match eq:
        case True{}:
          wit_true(x, y, t, u, k, he, strip_wit(t, u, Nat.add(k, 1n), Xd.heads_eq(t, u), {==}))
        case False{}:
          ({==}, ({==}, {==}))

# the result of prep is aligned with its input
# --------------------------------------------

def PrepOK(g: Xd.Go, +a: List<&2, Nat>, +b: List<&2, Nat>) -> Type:
  match g:
    case Xd.GStart{_, _, _}:
      Empty
    case Xd.GMarks{+x, +y}:
      Al(x, y, a, b)
    case Xd.GBad{+x, +y}:
      Al(x, y, a, b)
    case Xd.GBox{k, j, n, m, +a1, +a2, +b1, +b2, _, _}:
      &P:List<&2, Nat> -> &Q:List<&2, Nat> -> ({a == List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, a1, a2), Q)) : List<&2, Nat>}
        & ({b == List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, b1, b2), Q)) : List<&2, Nat>}
        & ({k == List.length(&2, Nat, P) : Nat} & ({j == List.length(&2, Nat, Q) : Nat}
        & ({n == List.length(&2, Nat, List.append(&2, Nat, a1, a2)) : Nat} & {m == List.length(&2, Nat, List.append(&2, Nat, b1, b2)) : Nat})))))

def fin_ok(bad: Bool, +i1: Nat, +i2: Nat, +P: List<&2, Nat>, +Q: List<&2, Nat>, +a: List<&2, Nat>, +b: List<&2, Nat>, lo: Bool, hi: Bool) ->
  PrepOK(Xd.prep.box.fin(bad, List.length(&2, Nat, P), List.length(&2, Nat, Q), List.length(&2, Nat, a), List.length(&2, Nat, b), a, b, i1, i2, lo, hi), List.append(&2, Nat, P, List.append(&2, Nat, a, Q)), List.append(&2, Nat, P, List.append(&2, Nat, b, Q))):
  match bad:
    case True{}:
      al_all(P, Q, a, b)
    case False{}:
      (P, (Q, (
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, P, List.append(&2, Nat, z, Q)), a, List.append(&2, Nat, List.take(&2, Nat, a, i1), List.drop(&2, Nat, a, i1)), sy(List<&2, Nat>, List.append(&2, Nat, List.take(&2, Nat, a, i1), List.drop(&2, Nat, a, i1)), a, take_drop(a, i1))),
        (Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, P, List.append(&2, Nat, z, Q)), b, List.append(&2, Nat, List.take(&2, Nat, b, i2), List.drop(&2, Nat, b, i2)), sy(List<&2, Nat>, List.append(&2, Nat, List.take(&2, Nat, b, i2), List.drop(&2, Nat, b, i2)), b, take_drop(b, i2))),
        ({==}, ({==},
        (Equal.cong(List<&2, Nat>, Nat, z => List.length(&2, Nat, z), a, List.append(&2, Nat, List.take(&2, Nat, a, i1), List.drop(&2, Nat, a, i1)), sy(List<&2, Nat>, List.append(&2, Nat, List.take(&2, Nat, a, i1), List.drop(&2, Nat, a, i1)), a, take_drop(a, i1))),
         Equal.cong(List<&2, Nat>, Nat, z => List.length(&2, Nat, z), b, List.append(&2, Nat, List.take(&2, Nat, b, i2), List.drop(&2, Nat, b, i2)), sy(List<&2, Nat>, List.append(&2, Nat, List.take(&2, Nat, b, i2), List.drop(&2, Nat, b, i2)), b, take_drop(b, i2))))))))))

def box_ok(s: Xd.Spl, +P: List<&2, Nat>, +Q: List<&2, Nat>, +a: List<&2, Nat>, +b: List<&2, Nat>) ->
  PrepOK(Xd.prep.box(List.length(&2, Nat, P), List.length(&2, Nat, Q), List.length(&2, Nat, a), List.length(&2, Nat, b), a, b, s), List.append(&2, Nat, P, List.append(&2, Nat, a, Q)), List.append(&2, Nat, P, List.append(&2, Nat, b, Q))):
  match s:
    case Xd.Spl{+i1, +i2, lo, hi}:
      fin_ok(Bool.or(Bool.or(Bool.or(Nat.is_gt(i1, List.length(&2, Nat, a)), Nat.is_gt(i2, List.length(&2, Nat, b))), Bool.and(Nat.is_eq(i1, 0n), Nat.is_eq(i2, 0n))), Bool.and(Nat.is_eq(i1, List.length(&2, Nat, a)), Nat.is_eq(i2, List.length(&2, Nat, b)))), i1, i2, P, Q, a, b, lo, hi)

def mid_ok(+a: List<&2, Nat>, +b: List<&2, Nat>, +mn: Bool, +mx: Nat, +P: List<&2, Nat>, +Q: List<&2, Nat>) ->
  PrepOK(Xd.prep.mid(mn, mx, List.length(&2, Nat, P), List.length(&2, Nat, Q), a, b), List.append(&2, Nat, P, List.append(&2, Nat, a, Q)), List.append(&2, Nat, P, List.append(&2, Nat, b, Q))):
  match a b:
    case Nil{} Nil{}:
      al_all(P, Q, Nil{}, Nil{})
    case Nil{} _ <> _:
      al_all(P, Q, Nil{}, b)
    case _ <> _ Nil{}:
      al_all(P, Q, a, Nil{})
    case _ <> _ _ <> _:
      box_ok(Xd.split(mn, mx, a, b, List.length(&2, Nat, a), List.length(&2, Nat, b)), P, Q, a, b)

def unrev(+x: List<&2, Nat>, +ra2: List<&2, Nat>, +R: List<&2, Nat>, e: {List.reverse(&2, Nat, x) == List.append(&2, Nat, R, ra2) : List<&2, Nat>}) -> {x == List.append(&2, Nat, List.reverse(&2, Nat, ra2), List.reverse(&2, Nat, R)) : List<&2, Nat>}:
  Equal.trans(List<&2, Nat>, x, List.reverse(&2, Nat, List.reverse(&2, Nat, x)), List.append(&2, Nat, List.reverse(&2, Nat, ra2), List.reverse(&2, Nat, R)),
    sy(List<&2, Nat>, List.reverse(&2, Nat, List.reverse(&2, Nat, x)), x, rev_rev(x)),
    Equal.trans(List<&2, Nat>, List.reverse(&2, Nat, List.reverse(&2, Nat, x)), List.reverse(&2, Nat, List.append(&2, Nat, R, ra2)), List.append(&2, Nat, List.reverse(&2, Nat, ra2), List.reverse(&2, Nat, R)),
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.reverse(&2, Nat, z), List.reverse(&2, Nat, x), List.append(&2, Nat, R, ra2), e),
      rev_app(R, ra2)))

def tail_ok(S2: Xd.Strip, +mn: Bool, +mx: Nat, +P: List<&2, Nat>, +R: List<&2, Nat>, +x: List<&2, Nat>, +y: List<&2, Nat>,
  e1: {List.reverse(&2, Nat, x) == List.append(&2, Nat, R, sa(S2)) : List<&2, Nat>}, e2: {List.reverse(&2, Nat, y) == List.append(&2, Nat, R, sb(S2)) : List<&2, Nat>}, e3: {sk(S2) == Nat.add(List.length(&2, Nat, R), 0n) : Nat}) ->
  PrepOK(Xd.prep.tail(mn, mx, List.length(&2, Nat, P), S2), List.append(&2, Nat, P, x), List.append(&2, Nat, P, y)):
  match S2:
    case Xd.Strip{+ra2, +rb2, +j}:
      +Q = List.reverse(&2, Nat, R)
      %sy(List<&2, Nat>, x, List.append(&2, Nat, List.reverse(&2, Nat, ra2), Q), unrev(x, ra2, R, e1)) : PrepOK(Xd.prep.mid(mn, mx, List.length(&2, Nat, P), j, List.reverse(&2, Nat, ra2), List.reverse(&2, Nat, rb2)), List.append(&2, Nat, P, _), List.append(&2, Nat, P, y))
      %sy(List<&2, Nat>, y, List.append(&2, Nat, List.reverse(&2, Nat, rb2), Q), unrev(y, rb2, R, e2)) : PrepOK(Xd.prep.mid(mn, mx, List.length(&2, Nat, P), j, List.reverse(&2, Nat, ra2), List.reverse(&2, Nat, rb2)), List.append(&2, Nat, P, List.append(&2, Nat, List.reverse(&2, Nat, ra2), Q)), List.append(&2, Nat, P, _))
      %sy(Nat, j, List.length(&2, Nat, Q), Equal.trans(Nat, j, List.length(&2, Nat, R), List.length(&2, Nat, Q), Equal.trans(Nat, j, Nat.add(List.length(&2, Nat, R), 0n), List.length(&2, Nat, R), e3, add_zero(List.length(&2, Nat, R))), sy(Nat, List.length(&2, Nat, List.reverse(&2, Nat, R)), List.length(&2, Nat, R), rev_len(R)))) : PrepOK(Xd.prep.mid(mn, mx, List.length(&2, Nat, P), _, List.reverse(&2, Nat, ra2), List.reverse(&2, Nat, rb2)), List.append(&2, Nat, P, List.append(&2, Nat, List.reverse(&2, Nat, ra2), Q)), List.append(&2, Nat, P, List.append(&2, Nat, List.reverse(&2, Nat, rb2), Q)))
      mid_ok(List.reverse(&2, Nat, ra2), List.reverse(&2, Nat, rb2), mn, mx, P, Q)

def head_ok.go(+x: List<&2, Nat>, +y: List<&2, Nat>, +mn: Bool, +mx: Nat, +P: List<&2, Nat>, w: Wit(List.reverse(&2, Nat, x), List.reverse(&2, Nat, y), 0n, Xd.heads_eq(List.reverse(&2, Nat, x), List.reverse(&2, Nat, y)))) ->
  PrepOK(Xd.prep.tail(mn, mx, List.length(&2, Nat, P), Xd.strip_h(List.reverse(&2, Nat, x), List.reverse(&2, Nat, y), 0n, Xd.heads_eq(List.reverse(&2, Nat, x), List.reverse(&2, Nat, y)))), List.append(&2, Nat, P, x), List.append(&2, Nat, P, y)):
  match w:
    case (e1, (e2, e3)):
      tail_ok(Xd.strip_h(List.reverse(&2, Nat, x), List.reverse(&2, Nat, y), 0n, Xd.heads_eq(List.reverse(&2, Nat, x), List.reverse(&2, Nat, y))), mn, mx, P, spre(List.reverse(&2, Nat, x), List.reverse(&2, Nat, y), Xd.heads_eq(List.reverse(&2, Nat, x), List.reverse(&2, Nat, y))), x, y, e1, e2, e3)

def head_ok(S: Xd.Strip, +mn: Bool, +mx: Nat, +P: List<&2, Nat>, +a: List<&2, Nat>, +b: List<&2, Nat>,
  ea: {a == List.append(&2, Nat, P, sa(S)) : List<&2, Nat>}, eb: {b == List.append(&2, Nat, P, sb(S)) : List<&2, Nat>}, ek: {sk(S) == Nat.add(List.length(&2, Nat, P), 0n) : Nat}) ->
  PrepOK(Xd.prep.head(mn, mx, S), a, b):
  match S:
    case Xd.Strip{+x, +y, +k}:
      %sy(List<&2, Nat>, a, List.append(&2, Nat, P, x), ea) : PrepOK(Xd.prep.head(mn, mx, Xd.Strip{x, y, k}), _, b)
      %sy(List<&2, Nat>, b, List.append(&2, Nat, P, y), eb) : PrepOK(Xd.prep.head(mn, mx, Xd.Strip{x, y, k}), List.append(&2, Nat, P, x), _)
      %sy(Nat, k, List.length(&2, Nat, P), Equal.trans(Nat, k, Nat.add(List.length(&2, Nat, P), 0n), List.length(&2, Nat, P), ek, add_zero(List.length(&2, Nat, P)))) : PrepOK(Xd.prep.head(mn, mx, Xd.Strip{x, y, _}), List.append(&2, Nat, P, x), List.append(&2, Nat, P, y))
      head_ok.go(x, y, mn, mx, P, strip_wit(List.reverse(&2, Nat, x), List.reverse(&2, Nat, y), 0n, Xd.heads_eq(List.reverse(&2, Nat, x), List.reverse(&2, Nat, y)), {==}))

def prep_ok.go(+mn: Bool, +mx: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>, w: Wit(a, b, 0n, Xd.heads_eq(a, b))) -> PrepOK(Xd.prep(mn, mx, a, b), a, b):
  match w:
    case (ea, (eb, ek)):
      head_ok(Xd.strip_h(a, b, 0n, Xd.heads_eq(a, b)), mn, mx, spre(a, b, Xd.heads_eq(a, b)), a, b, ea, eb, ek)

def prep_ok(+mn: Bool, +mx: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>) -> PrepOK(Xd.prep(mn, mx, a, b), a, b):
  prep_ok.go(mn, mx, a, b, strip_wit(a, b, 0n, Xd.heads_eq(a, b), {==}))

def box_zero(+P: List<&2, Nat>, +Q: List<&2, Nat>, +a1: List<&2, Nat>, +a2: List<&2, Nat>, +b1: List<&2, Nat>, +b2: List<&2, Nat>, +k: Nat, +j: Nat, +n: Nat, +m: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>,
  ea: {a == List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, a1, a2), Q)) : List<&2, Nat>}, eb: {b == List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, b1, b2), Q)) : List<&2, Nat>},
  ek: {k == List.length(&2, Nat, P) : Nat}, ej: {j == List.length(&2, Nat, Q) : Nat}, en: {n == List.length(&2, Nat, List.append(&2, Nat, a1, a2)) : Nat}, em: {m == List.length(&2, Nat, List.append(&2, Nat, b1, b2)) : Nat}) ->
  Al(Xd.wrap(k, j, Xd.repeat(n, True{}, Nil{})), Xd.wrap(k, j, Xd.repeat(m, True{}, Nil{})), a, b):
  %sy(Nat, k, List.length(&2, Nat, P), ek) : Al(Xd.wrap(_, j, Xd.repeat(n, True{}, Nil{})), Xd.wrap(_, j, Xd.repeat(m, True{}, Nil{})), a, b)
  %sy(Nat, j, List.length(&2, Nat, Q), ej) : Al(Xd.wrap(List.length(&2, Nat, P), _, Xd.repeat(n, True{}, Nil{})), Xd.wrap(List.length(&2, Nat, P), _, Xd.repeat(m, True{}, Nil{})), a, b)
  %sy(Nat, n, List.length(&2, Nat, List.append(&2, Nat, a1, a2)), en) : Al(Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), Xd.repeat(_, True{}, Nil{})), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), Xd.repeat(m, True{}, Nil{})), a, b)
  %sy(Nat, m, List.length(&2, Nat, List.append(&2, Nat, b1, b2)), em) : Al(Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), Xd.repeat(List.length(&2, Nat, List.append(&2, Nat, a1, a2)), True{}, Nil{})), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), Xd.repeat(_, True{}, Nil{})), a, b)
  %sy(List<&2, Nat>, a, List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, a1, a2), Q)), ea) : Al(Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), Xd.repeat(List.length(&2, Nat, List.append(&2, Nat, a1, a2)), True{}, Nil{})), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), Xd.repeat(List.length(&2, Nat, List.append(&2, Nat, b1, b2)), True{}, Nil{})), _, b)
  %sy(List<&2, Nat>, b, List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, b1, b2), Q)), eb) : Al(Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), Xd.repeat(List.length(&2, Nat, List.append(&2, Nat, a1, a2)), True{}, Nil{})), Xd.wrap(List.length(&2, Nat, P), List.length(&2, Nat, Q), Xd.repeat(List.length(&2, Nat, List.append(&2, Nat, b1, b2)), True{}, Nil{})), List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, a1, a2), Q)), _)
  al_all(P, Q, List.append(&2, Nat, a1, a2), List.append(&2, Nat, b1, b2))

def go_al0(g: Xd.Go, +par: Nat, +mx: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>, ok: PrepOK(g, a, b)) ->
  AlM(Spec.marks_of(Xd.go(0n, 0n, g, par, mx)), a, b):
  match g:
    case Xd.GStart{_, _, _}:
      match ok:
    case Xd.GMarks{+x, +y}:
      ok
    case Xd.GBad{+x, +y}:
      ok
    case Xd.GBox{k, j, n, m, +a1, +a2, +b1, +b2, lo, hi}:
      match ok:
        case (P, (Q, (ea, (eb, (ek, (ej, (en, em))))))):
          box_zero(P, Q, a1, a2, b1, b2, k, j, n, m, a, b, ea, eb, ek, ej, en, em)

def join_al(x: Xd.Run, y: Xd.Run, +P: List<&2, Nat>, +Q: List<&2, Nat>, +a1: List<&2, Nat>, +a2: List<&2, Nat>, +b1: List<&2, Nat>, +b2: List<&2, Nat>, ix: AlM(Spec.marks_of(x), a1, b1), iy: AlM(Spec.marks_of(y), a2, b2)) ->
  AlM(Spec.marks_of(Xd.run.join(List.length(&2, Nat, P), List.length(&2, Nat, Q), x, y)), List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, a1, a2), Q)), List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, b1, b2), Q))):
  match x y:
    case Xd.Run{Xd.Marks{+u1, +v1}, _, _} Xd.Run{Xd.Marks{+u2, +v2}, _, _}:
      al_wrap(P, Q, List.append(&2, Nat, a1, a2), List.append(&2, Nat, b1, b2), List.append(&2, Bool, u1, u2), List.append(&2, Bool, v1, v2), al_app(u1, v1, a1, b1, u2, v2, a2, b2, ix, iy))

def box_join(+x: Xd.Run, +y: Xd.Run, +P: List<&2, Nat>, +Q: List<&2, Nat>, +a1: List<&2, Nat>, +a2: List<&2, Nat>, +b1: List<&2, Nat>, +b2: List<&2, Nat>, +k: Nat, +j: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>,
  ea: {a == List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, a1, a2), Q)) : List<&2, Nat>}, eb: {b == List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, b1, b2), Q)) : List<&2, Nat>},
  ek: {k == List.length(&2, Nat, P) : Nat}, ej: {j == List.length(&2, Nat, Q) : Nat},
  ix: AlM(Spec.marks_of(x), a1, b1), iy: AlM(Spec.marks_of(y), a2, b2)) ->
  AlM(Spec.marks_of(Xd.run.join(k, j, x, y)), a, b):
  %sy(Nat, k, List.length(&2, Nat, P), ek) : AlM(Spec.marks_of(Xd.run.join(_, j, x, y)), a, b)
  %sy(Nat, j, List.length(&2, Nat, Q), ej) : AlM(Spec.marks_of(Xd.run.join(List.length(&2, Nat, P), _, x, y)), a, b)
  %sy(List<&2, Nat>, a, List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, a1, a2), Q)), ea) : AlM(Spec.marks_of(Xd.run.join(List.length(&2, Nat, P), List.length(&2, Nat, Q), x, y)), _, b)
  %sy(List<&2, Nat>, b, List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, b1, b2), Q)), eb) : AlM(Spec.marks_of(Xd.run.join(List.length(&2, Nat, P), List.length(&2, Nat, Q), x, y)), List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, a1, a2), Q)), _)
  join_al(x, y, P, Q, a1, a2, b1, b2, ix, iy)

def go_box2(+par: Nat, +p: Nat, +mx: Nat, +k: Nat, +j: Nat, -n: Nat, -m: Nat, +a1: List<&2, Nat>, +a2: List<&2, Nat>, +b1: List<&2, Nat>, +b2: List<&2, Nat>, +lo: Bool, +hi: Bool, +P: List<&2, Nat>, +Q: List<&2, Nat>, +a: List<&2, Nat>, +b: List<&2, Nat>,
  +ea: {a == List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, a1, a2), Q)) : List<&2, Nat>}, +eb: {b == List.append(&2, Nat, P, List.append(&2, Nat, List.append(&2, Nat, b1, b2), Q)) : List<&2, Nat>},
  +ek: {k == List.length(&2, Nat, P) : Nat}, +ej: {j == List.length(&2, Nat, Q) : Nat},
  ih1: @m2:Bool -> @x:List<&2, Nat> -> @y:List<&2, Nat> -> @q:Nat -> AlM(Spec.marks_of(Xd.go(p, 1n, Xd.GStart{m2, x, y}, q, mx)), x, y),
  ih2: @m2:Bool -> @x:List<&2, Nat> -> @y:List<&2, Nat> -> @q:Nat -> AlM(Spec.marks_of(Xd.go(p, 1n, Xd.GStart{m2, x, y}, q, mx)), x, y)) ->
  AlM(Spec.marks_of(Xd.go(1n+p, 0n, Xd.GBox{k, j, n, m, a1, a2, b1, b2, lo, hi}, par, mx)), a, b):
  match par:
    case 0n:
      box_join(Xd.go(p, 1n, Xd.GStart{lo, a1, b1}, 0n, mx), Xd.go(p, 1n, Xd.GStart{hi, a2, b2}, 0n, mx), P, Q, a1, a2, b1, b2, k, j, a, b, ea, eb, ek, ej, ih1(lo, a1, b1, 0n), ih2(hi, a2, b2, 0n))
    case 1n+q:
      box_join(Xd.go(p, 1n, Xd.GStart{lo, a1, b1}, q, mx), Xd.go(p, 1n, Xd.GStart{hi, a2, b2}, q, mx), P, Q, a1, a2, b1, b2, k, j, a, b, ea, eb, ek, ej, ih1(lo, a1, b1, q), ih2(hi, a2, b2, q))

def go_stp2(g: Xd.Go, +p: Nat, +par: Nat, +mx: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>, ok: PrepOK(g, a, b),
  ih1: @m2:Bool -> @x:List<&2, Nat> -> @y:List<&2, Nat> -> @q:Nat -> AlM(Spec.marks_of(Xd.go(p, 1n, Xd.GStart{m2, x, y}, q, mx)), x, y),
  ih2: @m2:Bool -> @x:List<&2, Nat> -> @y:List<&2, Nat> -> @q:Nat -> AlM(Spec.marks_of(Xd.go(p, 1n, Xd.GStart{m2, x, y}, q, mx)), x, y)) ->
  AlM(Spec.marks_of(Xd.go(1n+p, 0n, g, par, mx)), a, b):
  match g:
    case Xd.GStart{_, _, _}:
      match ok:
    case Xd.GMarks{+x, +y}:
      ok
    case Xd.GBad{+x, +y}:
      ok
    case Xd.GBox{+k, +j, n, m, +a1, +a2, +b1, +b2, +lo, +hi}:
      match ok:
        case (P, (Q, (ea, (eb, (ek, (ej, _)))))):
          go_box2(par, p, mx, k, j, n, m, a1, a2, b1, b2, lo, hi, P, Q, a, b, ea, eb, ek, ej, ih1, ih2)

def go_al(+depth: Nat, +mn: Bool, +a: List<&2, Nat>, +b: List<&2, Nat>, +par: Nat, +mx: Nat) ->
  AlM(Spec.marks_of(Xd.go(depth, 1n, Xd.GStart{mn, a, b}, par, mx)), a, b):
  match depth:
    case 0n:
      go_al0(Xd.prep(mn, mx, a, b), par, mx, a, b, prep_ok(mn, mx, a, b))
    case 1n+p:
      go_stp2(Xd.prep(mn, mx, a, b), p, par, mx, a, b, prep_ok(mn, mx, a, b),
        m2 => x => y => q => go_al(p, m2, x, y, q, mx),
        m2 => x => y => q => go_al(p, m2, x, y, q, mx))

# from ids back to records
# ------------------------

def unm_rec(+a: List<&2, Xd.Rec>, +ma: List<&2, Bool>) -> {Spec.unmarked(a, ma) == um(Xd.rec_ids(a), ma) : List<&2, Nat>}:
  match a ma:
    case Nil{} Nil{}:
      {==}
    case Nil{} _ <> _:
      {==}
    case _ <> _ Nil{}:
      {==}
    case Xd.Rec{+i, _} <> +t False{} <> +r:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => i <> z, Spec.unmarked(t, r), um(Xd.rec_ids(t), r), unm_rec(t, r))
    case _ <> +t True{} <> +r:
      unm_rec(t, r)

def rec_len(+a: List<&2, Xd.Rec>) -> {List.length(&2, Nat, Xd.rec_ids(a)) == List.length(&2, Xd.Rec, a) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Xd.Rec{_, _} <> +t:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nat, Xd.rec_ids(t)), List.length(&2, Xd.Rec, t), rec_len(t))

def is_eq_e(+x: Nat, +y: Nat, h: {x == y : Nat}) -> {Nat.is_eq(x, y) == True{} : Bool}:
  %h : {Nat.is_eq(x, _) == True{} : Bool}
  is_eq_refl(x)

def same_refl(+x: List<&2, Nat>) -> {Spec.same_ids(x, x) == True{} : Bool}:
  match x:
    case Nil{}:
      {==}
    case +h <> +t:
      %sy(Bool, Spec.same_ids(t, t), True{}, same_refl(t)) : {Bool.and(Nat.is_eq(h, h), _) == True{} : Bool}
      %sy(Bool, Nat.is_eq(h, h), True{}, is_eq_refl(h)) : {Bool.and(_, True{}) == True{} : Bool}
      {==}

def sids_eq(+x: List<&2, Nat>, +y: List<&2, Nat>, h: {x == y : List<&2, Nat>}) -> {Spec.same_ids(x, y) == True{} : Bool}:
  %h : {Spec.same_ids(x, _) == True{} : Bool}
  same_refl(x)

def final_go(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, e1: {List.length(&2, Bool, ma) == List.length(&2, Nat, Xd.rec_ids(a)) : Nat}, e2: {List.length(&2, Bool, mb) == List.length(&2, Nat, Xd.rec_ids(b)) : Nat}, e3: {um(Xd.rec_ids(a), ma) == um(Xd.rec_ids(b), mb) : List<&2, Nat>}) ->
  {Spec.marks_ok(Xd.Marks{ma, mb}, a, b) == True{} : Bool}:
  +eqA = {is_eq_e(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a), Equal.trans(Nat, List.length(&2, Bool, ma), List.length(&2, Nat, Xd.rec_ids(a)), List.length(&2, Xd.Rec, a), e1, rec_len(a))) : {Nat.is_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a)) == True{} : Bool}}
  +eqB = {is_eq_e(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b), Equal.trans(Nat, List.length(&2, Bool, mb), List.length(&2, Nat, Xd.rec_ids(b)), List.length(&2, Xd.Rec, b), e2, rec_len(b))) : {Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b)) == True{} : Bool}}
  +eqS = {sids_eq(Spec.unmarked(a, ma), Spec.unmarked(b, mb), Equal.trans(List<&2, Nat>, Spec.unmarked(a, ma), um(Xd.rec_ids(a), ma), Spec.unmarked(b, mb), unm_rec(a, ma), Equal.trans(List<&2, Nat>, um(Xd.rec_ids(a), ma), um(Xd.rec_ids(b), mb), Spec.unmarked(b, mb), e3, sy(List<&2, Nat>, Spec.unmarked(b, mb), um(Xd.rec_ids(b), mb), unm_rec(b, mb))))) : {Spec.same_ids(Spec.unmarked(a, ma), Spec.unmarked(b, mb)) == True{} : Bool}}
  %sy(Bool, Nat.is_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a)), True{}, eqA) : {Bool.and(Bool.and(_, Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b))), Spec.same_ids(Spec.unmarked(a, ma), Spec.unmarked(b, mb))) == True{} : Bool}
  %sy(Bool, Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b)), True{}, eqB) : {Bool.and(Bool.and(True{}, _), Spec.same_ids(Spec.unmarked(a, ma), Spec.unmarked(b, mb))) == True{} : Bool}
  %sy(Bool, Spec.same_ids(Spec.unmarked(a, ma), Spec.unmarked(b, mb)), True{}, eqS) : {Bool.and(Bool.and(True{}, True{}), _) == True{} : Bool}
  {==}

def final(m: Xd.Marks, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, al: AlM(m, Xd.rec_ids(a), Xd.rec_ids(b))) -> {Spec.marks_ok(m, a, b) == True{} : Bool}:
  match m:
    case Xd.Marks{+ma, +mb}:
      match al:
        case (e1, (e2, e3)):
          final_go(ma, mb, a, b, e1, e2, e3)

def Laws.compare_aligned(m, a, b):
  +ai = Xd.rec_ids(a)
  +bi = Xd.rec_ids(b)
  +n = List.length(&2, Nat, ai)
  +l = List.length(&2, Nat, bi)
  +root = Xd.bogosqrt.go(48n, Nat.add(Nat.add(n, l), 3n), 1n)
  final(Spec.marks_of(Xd.compare(m, a, b)), a, b, go_al(Nat.add(n, l), m, ai, bi, 6n, Xd.nat_pick(Nat.is_gt(root, 256n), root, 256n)))

# build_faithful
# --------------
# gen is build_go without the accumulator. It spends the same fuel.

def gen(f: Nat, st: Xd.Bs) -> List<&2, Xd.Hunk>:
  match f st:
    case 0n _:
      Nil{}
    case 1n+p Xd.BEnd{}:
      Nil{}
    case 1n+p Xd.BGo{+ma, +mb, +i1, +i2}:
      gen(p, Xd.bs_step(ma, mb, i1, i2))
    case 1n+p Xd.BHunk{Xd.Rn{+c1, ra}, Xd.Rn{+c2, rb}, +i1, +i2}:
      Xd.Hunk{i1, i2, c1, c2} <> gen(p, Xd.BGo{ra, rb, Nat.add(i1, c1), Nat.add(i2, c2)})

def gen_end(p: Nat) -> {gen(p, Xd.BEnd{}) == Nil{} : List<&2, Xd.Hunk>}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

def gen_ok(f: Nat, st: Xd.Bs, +acc: List<&2, Xd.Hunk>) -> {Xd.build_go(f, st, acc) == List.reverse.go(&2, Xd.Hunk, acc, gen(f, st)) : List<&2, Xd.Hunk>}:
  match f st:
    case 0n Xd.BGo{_, _, _, _}:
      {==}
    case 0n Xd.BHunk{_, _, _, _}:
      {==}
    case 0n Xd.BEnd{}:
      {==}
    case 1n+p Xd.BEnd{}:
      {==}
    case 1n+p Xd.BGo{+ma, +mb, +i1, +i2}:
      gen_ok(p, Xd.bs_step(ma, mb, i1, i2), acc)
    case 1n+p Xd.BHunk{Xd.Rn{+c1, ra}, Xd.Rn{+c2, rb}, +i1, +i2}:
      gen_ok(p, Xd.BGo{ra, rb, Nat.add(i1, c1), Nat.add(i2, c2)}, Xd.Hunk{i1, i2, c1, c2} <> acc)

def tr(m: List<&2, Bool>) -> Nat:
  match m:
    case True{} <> t:
      1n+tr(t)
    case False{} <> _:
      0n
    case Nil{}:
      0n

def rs(m: List<&2, Bool>) -> List<&2, Bool>:
  match m:
    case True{} <> t:
      rs(t)
    case False{} <> t:
      False{} <> t
    case Nil{}:
      Nil{}

def ones(n: Nat) -> List<&2, Bool>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      True{} <> ones(p)

def run_eq(+m: List<&2, Bool>, +k: Nat) -> {Xd.run_of(m, k) == Xd.Rn{Nat.add(tr(m), k), rs(m)} : Xd.Rn}:
  match m:
    case True{} <> +t:
      Equal.trans(Xd.Rn, Xd.run_of(t, Nat.add(k, 1n)), Xd.Rn{Nat.add(tr(t), Nat.add(k, 1n)), rs(t)}, Xd.Rn{1n+Nat.add(tr(t), k), rs(t)},
        run_eq(t, Nat.add(k, 1n)),
        Equal.cong(Nat, Xd.Rn, c => Xd.Rn{c, rs(t)}, Nat.add(tr(t), Nat.add(k, 1n)), 1n+Nat.add(tr(t), k), add_ass1(tr(t), k)))
    case False{} <> _:
      {==}
    case Nil{}:
      {==}

def run0(+m: List<&2, Bool>) -> {Xd.run_of(m, 0n) == Xd.Rn{tr(m), rs(m)} : Xd.Rn}:
  Equal.trans(Xd.Rn, Xd.run_of(m, 0n), Xd.Rn{Nat.add(tr(m), 0n), rs(m)}, Xd.Rn{tr(m), rs(m)},
    run_eq(m, 0n),
    Equal.cong(Nat, Xd.Rn, c => Xd.Rn{c, rs(m)}, Nat.add(tr(m), 0n), tr(m), add_zero(tr(m))))

def tr_split(+m: List<&2, Bool>) -> {m == List.append(&2, Bool, ones(tr(m)), rs(m)) : List<&2, Bool>}:
  match m:
    case True{} <> +t:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => True{} <> z, t, List.append(&2, Bool, ones(tr(t)), rs(t)), tr_split(t))
    case False{} <> _:
      {==}
    case Nil{}:
      {==}

def len_tr(+m: List<&2, Bool>) -> {List.length(&2, Bool, m) == Nat.add(tr(m), List.length(&2, Bool, rs(m))) : Nat}:
  match m:
    case True{} <> +t:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, t), Nat.add(tr(t), List.length(&2, Bool, rs(t))), len_tr(t))
    case False{} <> _:
      {==}
    case Nil{}:
      {==}

def pl(m: List<&2, Bool>) -> Bool:
  match m:
    case True{} <> _:
      False{}
    case False{} <> _:
      True{}
    case Nil{}:
      True{}

def pl_rs(+m: List<&2, Bool>) -> {pl(rs(m)) == True{} : Bool}:
  match m:
    case True{} <> +t:
      pl_rs(t)
    case False{} <> _:
      {==}
    case Nil{}:
      {==}

def tr_len_le(+m: List<&2, Bool>, +A: List<&2, Nat>, h: {List.length(&2, Bool, m) == List.length(&2, Nat, A) : Nat}) -> {Nat.is_le(tr(m), List.length(&2, Nat, A)) == True{} : Bool}:
  match m A:
    case True{} <> +t +x <> +u:
      tr_len_le(t, u, succ_inj(List.length(&2, Bool, t), List.length(&2, Nat, u), h))
    case True{} <> t Nil{}:
      absurd({Nat.is_le(1n+tr(t), 0n) == True{} : Bool}, nz_empty(List.length(&2, Bool, t), h))
    case False{} <> _ _:
      le_zero(List.length(&2, Nat, A))
    case Nil{} _:
      le_zero(List.length(&2, Nat, A))

def um_run(+m: List<&2, Bool>, +A: List<&2, Nat>, h: {List.length(&2, Bool, m) == List.length(&2, Nat, A) : Nat}) ->
  {um(A, m) == um(List.drop(&2, Nat, A, tr(m)), rs(m)) : List<&2, Nat>} & {List.length(&2, Bool, rs(m)) == List.length(&2, Nat, List.drop(&2, Nat, A, tr(m))) : Nat}:
  match m A:
    case True{} <> +t +x <> +u:
      um_run(t, u, succ_inj(List.length(&2, Bool, t), List.length(&2, Nat, u), h))
    case True{} <> t Nil{}:
      absurd({um(Nil{}, True{} <> t) == um(List.drop(&2, Nat, Nil{}, 1n+tr(t)), rs(t)) : List<&2, Nat>} & {List.length(&2, Bool, rs(t)) == List.length(&2, Nat, List.drop(&2, Nat, Nil{}, 1n+tr(t))) : Nat}, nz_empty(List.length(&2, Bool, t), h))
    case False{} <> +t +x <> +u:
      ({==}, h)
    case False{} <> t Nil{}:
      absurd({um(Nil{}, False{} <> t) == um(List.drop(&2, Nat, Nil{}, 0n), False{} <> t) : List<&2, Nat>} & {List.length(&2, Bool, False{} <> t) == List.length(&2, Nat, List.drop(&2, Nat, Nil{}, 0n)) : Nat}, nz_empty(List.length(&2, Bool, t), h))
    case Nil{} Nil{}:
      ({==}, {==})
    case Nil{} +x <> +u:
      absurd({um(x <> u, Nil{}) == um(List.drop(&2, Nat, x <> u, 0n), Nil{}) : List<&2, Nat>} & {List.length(&2, Bool, Nil{}) == List.length(&2, Nat, List.drop(&2, Nat, x <> u, 0n)) : Nat}, zn_empty(List.length(&2, Nat, u), h))

def and_l(a: Bool, -b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      ex_ft({False{} == True{} : Bool}, e)
    case True{}:
      {==}

def and_r(a: Bool, -b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}:
      ex_ft({b == True{} : Bool}, e)
    case True{}:
      e

def and_mk(-a: Bool, -b: Bool, x: {a == True{} : Bool}, y: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %sy(Bool, a, True{}, x) : {Bool.and(_, b) == True{} : Bool}
  %sy(Bool, b, True{}, y) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

def or_true_r(g: Bool, -x: Bool, e: {x == True{} : Bool}) -> {Bool.or(g, x) == True{} : Bool}:
  match g:
    case True{}:
      {==}
    case False{}:
      e

def le_succ(+a: Nat) -> {Nat.is_le(a, 1n+a) == True{} : Bool}:
  le_step(a, a, le_refl(a))

def sub_zero(q: Nat) -> {Nat.sub(q, 0n) == q : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      {==}

def sub_self(i: Nat) -> {Nat.sub(i, i) == 0n : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      sub_self(p)

def sub_s(+h: Nat, +at: Nat, x: {Nat.is_le(1n+at, h) == True{} : Bool}) -> {Nat.sub(h, at) == 1n+Nat.sub(h, 1n+at) : Nat}:
  match h at:
    case 0n _:
      ex_ft({Nat.sub(0n, at) == 1n+Nat.sub(0n, 1n+at) : Nat}, x)
    case 1n+q 0n:
      Equal.cong(Nat, Nat, n => 1n+n, q, Nat.sub(q, 0n), sy(Nat, Nat.sub(q, 0n), q, sub_zero(q)))
    case 1n+q 1n+a:
      sub_s(q, a, x)

def lt_of_le(a: Nat, b: Nat, h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      ex_ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      ex_ft({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      lt_of_le(p, q, h)

def le_of_lt(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      ex_ft({Nat.is_le(1n+0n, 0n) == True{} : Bool}, h)
    case 0n 1n+q:
      le_zero(q)
    case 1n+p 0n:
      ex_ft({Nat.is_le(1n+1n+p, 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      le_of_lt(p, q, h)

def le_down(+at: Nat, +N: Nat, x: {Nat.is_le(1n+at, N) == True{} : Bool}) -> {Nat.is_le(at, N) == True{} : Bool}:
  le_trans(at, 1n+at, N, le_succ(at), x)

def eq_shift(+N1: Nat, +N2: Nat, +at1: Nat, +at2: Nat, x: {Nat.is_le(1n+at1, N1) == True{} : Bool}, y: {Nat.is_le(1n+at2, N2) == True{} : Bool},
  e: {Nat.is_eq(Nat.sub(N1, 1n+at1), Nat.sub(N2, 1n+at2)) == True{} : Bool}) ->
  {Nat.is_eq(Nat.sub(N1, at1), Nat.sub(N2, at2)) == True{} : Bool}:
  %sy(Nat, Nat.sub(N1, at1), 1n+Nat.sub(N1, 1n+at1), sub_s(N1, at1, x)) : {Nat.is_eq(_, Nat.sub(N2, at2)) == True{} : Bool}
  %sy(Nat, Nat.sub(N2, at2), 1n+Nat.sub(N2, 1n+at2), sub_s(N2, at2, y)) : {Nat.is_eq(1n+Nat.sub(N1, 1n+at1), _) == True{} : Bool}
  e

def wf_parts(+l1: Bool, +l2: Bool, +eq: Bool, +fo: Bool, +pos: Bool, +r: Bool,
  +w: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r) == True{} : Bool}) ->
  {l1 == True{} : Bool} & ({l2 == True{} : Bool} & ({eq == True{} : Bool} & ({fo == True{} : Bool} & ({pos == True{} : Bool} & {r == True{} : Bool})))):
  +w1 = {and_l(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r, w) : {Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos) == True{} : Bool}}
  +w2 = {and_l(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos, w1) : {Bool.and(Bool.and(Bool.and(l1, l2), eq), fo) == True{} : Bool}}
  +w3 = {and_l(Bool.and(Bool.and(l1, l2), eq), fo, w2) : {Bool.and(Bool.and(l1, l2), eq) == True{} : Bool}}
  +w4 = {and_l(Bool.and(l1, l2), eq, w3) : {Bool.and(l1, l2) == True{} : Bool}}
  (and_l(l1, l2, w4), (and_r(l1, l2, w4), (and_r(Bool.and(l1, l2), eq, w3), (and_r(Bool.and(Bool.and(l1, l2), eq), fo, w2), (and_r(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos, w1), and_r(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r, w))))))

def wf_mk(-l1: Bool, -l2: Bool, -eq: Bool, -fo: Bool, -pos: Bool, -r: Bool, a: {l1 == True{} : Bool}, b: {l2 == True{} : Bool}, c: {eq == True{} : Bool}, d: {fo == True{} : Bool}, e: {pos == True{} : Bool}, f: {r == True{} : Bool}) ->
  {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r) == True{} : Bool}:
  and_mk(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r, and_mk(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos, and_mk(Bool.and(Bool.and(l1, l2), eq), fo, and_mk(Bool.and(l1, l2), eq, and_mk(l1, l2, a, b), c), d), e), f)

def wf_shift.go(+h1: Nat, +h2: Nat, -c1: Nat, -c2: Nat, g: Bool, +at1: Nat, +at2: Nat, -r: Bool, +x: {Nat.is_le(1n+at1, h1) == True{} : Bool}, +y: {Nat.is_le(1n+at2, h2) == True{} : Bool}, +e: {Nat.is_eq(Nat.sub(h1, 1n+at1), Nat.sub(h2, 1n+at2)) == True{} : Bool}, p: {Nat.is_le(1n, Nat.add(c1, c2)) == True{} : Bool}, q: {r == True{} : Bool}) ->
  {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_le(at1, h1), Nat.is_le(at2, h2)), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2))), Bool.or(g, Nat.is_lt(at1, h1))), Nat.is_le(1n, Nat.add(c1, c2))), r) == True{} : Bool}:
  wf_mk(Nat.is_le(at1, h1), Nat.is_le(at2, h2), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2)), Bool.or(g, Nat.is_lt(at1, h1)), Nat.is_le(1n, Nat.add(c1, c2)), r,
    le_down(at1, h1, x), le_down(at2, h2, y), eq_shift(h1, h2, at1, at2, x, y, e), or_true_r(g, Nat.is_lt(at1, h1), lt_of_le(at1, h1, x)), p, q)

def wf_shift.cons(+h1: Nat, +h2: Nat, +c1: Nat, +c2: Nat, g: Bool, +at1: Nat, +at2: Nat, -r: Bool, -h: Bool, parts: {Nat.is_le(1n+at1, h1) == True{} : Bool} & ({Nat.is_le(1n+at2, h2) == True{} : Bool} & ({Nat.is_eq(Nat.sub(h1, 1n+at1), Nat.sub(h2, 1n+at2)) == True{} : Bool} & ({Bool.or(h, Nat.is_lt(1n+at1, h1)) == True{} : Bool} & ({Nat.is_le(1n, Nat.add(c1, c2)) == True{} : Bool} & {r == True{} : Bool}))))) ->
  {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_le(at1, h1), Nat.is_le(at2, h2)), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2))), Bool.or(g, Nat.is_lt(at1, h1))), Nat.is_le(1n, Nat.add(c1, c2))), r) == True{} : Bool}:
  match parts:
    case (x, (y, (e, (_, (p, q))))):
      wf_shift.go(h1, h2, c1, c2, g, at1, at2, r, x, y, e, p, q)

def wf_shift(H: List<&2, Xd.Hunk>, +g: Bool, +h: Bool, +at1: Nat, +at2: Nat, +N1: Nat, +N2: Nat,
  +w: {Spec.wf(H, h, 1n+at1, 1n+at2, N1, N2) == True{} : Bool}) ->
  {Spec.wf(H, g, at1, at2, N1, N2) == True{} : Bool}:
  match H:
    case Nil{}:
      +x = {and_l(Nat.is_le(1n+at1, N1), Nat.is_le(1n+at2, N2), and_l(Bool.and(Nat.is_le(1n+at1, N1), Nat.is_le(1n+at2, N2)), Nat.is_eq(Nat.sub(N1, 1n+at1), Nat.sub(N2, 1n+at2)), w)) : {Nat.is_le(1n+at1, N1) == True{} : Bool}}
      +y = {and_r(Nat.is_le(1n+at1, N1), Nat.is_le(1n+at2, N2), and_l(Bool.and(Nat.is_le(1n+at1, N1), Nat.is_le(1n+at2, N2)), Nat.is_eq(Nat.sub(N1, 1n+at1), Nat.sub(N2, 1n+at2)), w)) : {Nat.is_le(1n+at2, N2) == True{} : Bool}}
      +e = {and_r(Bool.and(Nat.is_le(1n+at1, N1), Nat.is_le(1n+at2, N2)), Nat.is_eq(Nat.sub(N1, 1n+at1), Nat.sub(N2, 1n+at2)), w) : {Nat.is_eq(Nat.sub(N1, 1n+at1), Nat.sub(N2, 1n+at2)) == True{} : Bool}}
      and_mk(Bool.and(Nat.is_le(at1, N1), Nat.is_le(at2, N2)), Nat.is_eq(Nat.sub(N1, at1), Nat.sub(N2, at2)), and_mk(Nat.is_le(at1, N1), Nat.is_le(at2, N2), le_down(at1, N1, x), le_down(at2, N2, y)), eq_shift(N1, N2, at1, at2, x, y, e))
    case Xd.Hunk{+h1, +h2, +c1, +c2} <> t:
      wf_shift.cons(h1, h2, c1, c2, g, at1, at2, Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), N1, N2), h,
        wf_parts(Nat.is_le(1n+at1, h1), Nat.is_le(1n+at2, h2), Nat.is_eq(Nat.sub(h1, 1n+at1), Nat.sub(h2, 1n+at2)), Bool.or(h, Nat.is_lt(1n+at1, h1)), Nat.is_le(1n, Nat.add(c1, c2)), Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), N1, N2), w))

def le_false(+i: Nat, +st: Nat, x: {Nat.is_le(1n+i, st) == True{} : Bool}) -> {Nat.is_le(st, i) == False{} : Bool}:
  match i st:
    case 0n 0n:
      ex_ft({Nat.is_le(0n, 0n) == False{} : Bool}, x)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      ex_ft({Nat.is_le(0n, 1n+p) == False{} : Bool}, x)
    case 1n+p 1n+q:
      le_false(p, q, x)

def le_add_r(+a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      le_zero(b)
    case 1n+p:
      le_add_r(p, b)

def cov_core(+st: Nat, +ct: Nat, +at: Nat, +i: Nat, -rest: Bool, lt: {Nat.is_le(1n+i, at) == True{} : Bool}, la: {Nat.is_le(at, st) == True{} : Bool},
  ih: {Nat.is_le(1n+i, Nat.add(st, ct)) == True{} : Bool} -> {rest == False{} : Bool}) ->
  {Bool.or(Bool.and(Nat.is_le(st, i), Nat.is_lt(i, Nat.add(st, ct))), rest) == False{} : Bool}:
  +x = {le_trans(1n+i, at, st, lt, la) : {Nat.is_le(1n+i, st) == True{} : Bool}}
  %sy(Bool, Nat.is_le(st, i), False{}, le_false(i, st, x)) : {Bool.or(Bool.and(_, Nat.is_lt(i, Nat.add(st, ct))), rest) == False{} : Bool}
  ih(le_trans(1n+i, st, Nat.add(st, ct), x, le_add_r(st, ct)))

def cov_step(side: Bool, -g: Bool, +h1: Nat, +h2: Nat, +c1: Nat, +c2: Nat, +at1: Nat, +at2: Nat, -r: Bool, +i: Nat, -t: List<&2, Xd.Hunk>,
  parts: {Nat.is_le(at1, h1) == True{} : Bool} & ({Nat.is_le(at2, h2) == True{} : Bool} & ({Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2)) == True{} : Bool} & ({Bool.or(g, Nat.is_lt(at1, h1)) == True{} : Bool} & ({Nat.is_le(1n, Nat.add(c1, c2)) == True{} : Bool} & {r == True{} : Bool})))),
  lt: {Nat.is_le(1n+i, Spec.pick(side, at1, at2)) == True{} : Bool},
  ih: {Nat.is_le(1n+i, Spec.pick(side, Nat.add(h1, c1), Nat.add(h2, c2))) == True{} : Bool} -> {Spec.covered(t, i, side) == False{} : Bool}) ->
  {Bool.or(Bool.and(Nat.is_le(Spec.pick(side, h1, h2), i), Nat.is_lt(i, Nat.add(Spec.pick(side, h1, h2), Spec.pick(side, c1, c2)))), Spec.covered(t, i, side)) == False{} : Bool}:
  match side:
    case True{}:
      match parts:
        case (x, _):
          cov_core(h1, c1, at1, i, Spec.covered(t, i, True{}), lt, x, ih)
    case False{}:
      match parts:
        case (_, (y, _)):
          cov_core(h2, c2, at2, i, Spec.covered(t, i, False{}), lt, y, ih)

def cast_le(-x: Nat, -y: Nat, -b: Nat, e: {y == x : Nat}, h: {Nat.is_le(y, b) == True{} : Bool}) -> {Nat.is_le(x, b) == True{} : Bool}:
  %e : {Nat.is_le(_, b) == True{} : Bool}
  h

def add_succ_r(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  add_succ(a, b)


def cov_false(H: List<&2, Xd.Hunk>, +g: Bool, +at1: Nat, +at2: Nat, +N1: Nat, +N2: Nat, +i: Nat, +side: Bool,
  lt: {Nat.is_le(1n+i, Spec.pick(side, at1, at2)) == True{} : Bool}, +w: {Spec.wf(H, g, at1, at2, N1, N2) == True{} : Bool}) ->
  {Spec.covered(H, i, side) == False{} : Bool}:
  match H:
    case Nil{}:
      {==}
    case Xd.Hunk{+h1, +h2, +c1, +c2} <> +t:
      cov_step(side, g, h1, h2, c1, c2, at1, at2, Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), N1, N2), i, t,
        wf_parts(Nat.is_le(at1, h1), Nat.is_le(at2, h2), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2)), Bool.or(g, Nat.is_lt(at1, h1)), Nat.is_le(1n, Nat.add(c1, c2)), Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), N1, N2), w),
        lt,
        l => cov_false(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), N1, N2, i, side, l,
          and_r(Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_le(at1, h1), Nat.is_le(at2, h2)), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2))), Bool.or(g, Nat.is_lt(at1, h1))), Nat.is_le(1n, Nat.add(c1, c2))), Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), N1, N2), w)))

def Ap(+g1: Nat, +g2: Nat, +t: List<&2, Xd.Hunk>, +h1: Nat, +h2: Nat, +c1: Nat, +c2: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>) -> List<&2, Nat>:
  List.append(&2, Nat, List.take(&2, Nat, A, g1), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, g2), c2), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(g1, c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(g2, c2)))))

def apply_cons(+h1: Nat, +h2: Nat, +c1: Nat, +c2: Nat, +t: List<&2, Xd.Hunk>, +i1: Nat, +i2: Nat, +x: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>,
  e1: {Nat.is_le(1n+i1, h1) == True{} : Bool}, e2: {Nat.is_le(1n+i2, h2) == True{} : Bool}) ->
  {Ap(Nat.sub(h1, i1), Nat.sub(h2, i2), t, h1, h2, c1, c2, x <> A, x <> B) == x <> Ap(Nat.sub(h1, 1n+i1), Nat.sub(h2, 1n+i2), t, h1, h2, c1, c2, A, B) : List<&2, Nat>}:
  %sy(Nat, Nat.sub(h1, i1), 1n+Nat.sub(h1, 1n+i1), sub_s(h1, i1, e1)) : {Ap(_, Nat.sub(h2, i2), t, h1, h2, c1, c2, x <> A, x <> B) == x <> Ap(Nat.sub(h1, 1n+i1), Nat.sub(h2, 1n+i2), t, h1, h2, c1, c2, A, B) : List<&2, Nat>}
  %sy(Nat, Nat.sub(h2, i2), 1n+Nat.sub(h2, 1n+i2), sub_s(h2, i2, e2)) : {Ap(1n+Nat.sub(h1, 1n+i1), _, t, h1, h2, c1, c2, x <> A, x <> B) == x <> Ap(Nat.sub(h1, 1n+i1), Nat.sub(h2, 1n+i2), t, h1, h2, c1, c2, A, B) : List<&2, Nat>}
  {==}

def wf_two(+l1: Bool, +l2: Bool, +eq: Bool, +fo: Bool, +pos: Bool, -r: Bool,
  +w: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r) == True{} : Bool}) ->
  {l1 == True{} : Bool} & {l2 == True{} : Bool}:
  +w4 = {and_l(Bool.and(l1, l2), eq, and_l(Bool.and(Bool.and(l1, l2), eq), fo, and_l(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos, and_l(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r, w)))) : {Bool.and(l1, l2) == True{} : Bool}}
  (and_l(l1, l2, w4), and_r(l1, l2, w4))

def apply_cons.parts(+h1: Nat, +h2: Nat, +c1: Nat, +c2: Nat, +t: List<&2, Xd.Hunk>, +i1: Nat, +i2: Nat, +x: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, parts: {Nat.is_le(1n+i1, h1) == True{} : Bool} & {Nat.is_le(1n+i2, h2) == True{} : Bool}) ->
  {Ap(Nat.sub(h1, i1), Nat.sub(h2, i2), t, h1, h2, c1, c2, x <> A, x <> B) == x <> Ap(Nat.sub(h1, 1n+i1), Nat.sub(h2, 1n+i2), t, h1, h2, c1, c2, A, B) : List<&2, Nat>}:
  match parts:
    case (e1, e2):
      apply_cons(h1, h2, c1, c2, t, i1, i2, x, A, B, e1, e2)

def apply_shift(H: List<&2, Xd.Hunk>, +g: Bool, +i1: Nat, +i2: Nat, -N1: Nat, -N2: Nat, +x: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +w: {Spec.wf(H, g, 1n+i1, 1n+i2, N1, N2) == True{} : Bool}) ->
  {Spec.apply(H, i1, x <> A, i2, x <> B) == x <> Spec.apply(H, 1n+i1, A, 1n+i2, B) : List<&2, Nat>}:
  match H:
    case Nil{}:
      {==}
    case Xd.Hunk{+h1, +h2, +c1, +c2} <> +t:
      apply_cons.parts(h1, h2, c1, c2, t, i1, i2, x, A, B, wf_two(Nat.is_le(1n+i1, h1), Nat.is_le(1n+i2, h2), Nat.is_eq(Nat.sub(h1, 1n+i1), Nat.sub(h2, 1n+i2)), Bool.or(g, Nat.is_lt(1n+i1, h1)), Nat.is_le(1n, Nat.add(c1, c2)), Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), N1, N2), w))

def le_nlt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      ex_ft({Nat.is_lt(0n, 1n+p) == False{} : Bool}, h)
    case 1n+p 1n+q:
      le_nlt(p, q, h)

def cov_head_out(+st: Nat, +ct: Nat, +j: Nat, -c: Bool, +lt: {Nat.is_le(Nat.add(st, ct), j) == True{} : Bool}) ->
  {Bool.or(Bool.and(Nat.is_le(st, j), Nat.is_lt(j, Nat.add(st, ct))), c) == c : Bool}:
  %sy(Bool, Nat.is_le(st, j), True{}, le_trans(st, Nat.add(st, ct), j, le_add_r(st, ct), lt)) : {Bool.or(Bool.and(_, Nat.is_lt(j, Nat.add(st, ct))), c) == c : Bool}
  %sy(Bool, Nat.is_lt(j, Nat.add(st, ct)), False{}, le_nlt(Nat.add(st, ct), j, lt)) : {Bool.or(Bool.and(True{}, _), c) == c : Bool}
  {==}

def mask_skip(+n: Nat, +j: Nat, +side: Bool, +h1: Nat, +h2: Nat, +c1: Nat, +c2: Nat, +t: List<&2, Xd.Hunk>,
  +lt: {Nat.is_le(Nat.add(Spec.pick(side, h1, h2), Spec.pick(side, c1, c2)), j) == True{} : Bool}) ->
  {Spec.mask_go(n, j, Xd.Hunk{h1, h2, c1, c2} <> t, side) == Spec.mask_go(n, j, t, side) : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(List<&2, Bool>, Spec.covered(Xd.Hunk{h1, h2, c1, c2} <> t, j, side) <> Spec.mask_go(p, 1n+j, Xd.Hunk{h1, h2, c1, c2} <> t, side), Spec.covered(t, j, side) <> Spec.mask_go(p, 1n+j, Xd.Hunk{h1, h2, c1, c2} <> t, side), Spec.covered(t, j, side) <> Spec.mask_go(p, 1n+j, t, side),
        Equal.cong(Bool, List<&2, Bool>, b => b <> Spec.mask_go(p, 1n+j, Xd.Hunk{h1, h2, c1, c2} <> t, side), Spec.covered(Xd.Hunk{h1, h2, c1, c2} <> t, j, side), Spec.covered(t, j, side), cov_head_out(Spec.pick(side, h1, h2), Spec.pick(side, c1, c2), j, Spec.covered(t, j, side), lt)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Spec.covered(t, j, side) <> z, Spec.mask_go(p, 1n+j, Xd.Hunk{h1, h2, c1, c2} <> t, side), Spec.mask_go(p, 1n+j, t, side), mask_skip(p, 1n+j, side, h1, h2, c1, c2, t, le_step(Nat.add(Spec.pick(side, h1, h2), Spec.pick(side, c1, c2)), j, lt))))

def cov_head_in(+st: Nat, +E: Nat, +j: Nat, -c: Bool, lo: {Nat.is_le(st, j) == True{} : Bool}, hi: {Nat.is_le(1n+j, E) == True{} : Bool}) ->
  {Bool.or(Bool.and(Nat.is_le(st, j), Nat.is_lt(j, E)), c) == True{} : Bool}:
  %sy(Bool, Nat.is_le(st, j), True{}, lo) : {Bool.or(Bool.and(_, Nat.is_lt(j, E)), c) == True{} : Bool}
  %sy(Bool, Nat.is_lt(j, E), True{}, lt_of_le(j, E, hi)) : {Bool.or(Bool.and(True{}, _), c) == True{} : Bool}
  {==}

def mask_in(+n: Nat, +j: Nat, +side: Bool, +h1: Nat, +h2: Nat, +c1: Nat, +c2: Nat, +t: List<&2, Xd.Hunk>,
  +lo: {Nat.is_le(Spec.pick(side, h1, h2), j) == True{} : Bool},
  +hi: {Nat.is_le(Nat.add(j, n), Nat.add(Spec.pick(side, h1, h2), Spec.pick(side, c1, c2))) == True{} : Bool}) ->
  {Spec.mask_go(n, j, Xd.Hunk{h1, h2, c1, c2} <> t, side) == ones(n) : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +E = Nat.add(Spec.pick(side, h1, h2), Spec.pick(side, c1, c2))
      +hi2 = {cast_le(1n+Nat.add(j, p), Nat.add(j, 1n+p), E, add_succ_r(j, p), hi) : {Nat.is_le(1n+Nat.add(j, p), E) == True{} : Bool}}
      Equal.trans(List<&2, Bool>, Spec.covered(Xd.Hunk{h1, h2, c1, c2} <> t, j, side) <> Spec.mask_go(p, 1n+j, Xd.Hunk{h1, h2, c1, c2} <> t, side), True{} <> Spec.mask_go(p, 1n+j, Xd.Hunk{h1, h2, c1, c2} <> t, side), ones(1n+p),
        Equal.cong(Bool, List<&2, Bool>, b => b <> Spec.mask_go(p, 1n+j, Xd.Hunk{h1, h2, c1, c2} <> t, side), Spec.covered(Xd.Hunk{h1, h2, c1, c2} <> t, j, side), True{}, cov_head_in(Spec.pick(side, h1, h2), E, j, Spec.covered(t, j, side), lo, le_trans(1n+j, 1n+Nat.add(j, p), E, le_add_r(j, p), hi2))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, z => True{} <> z, Spec.mask_go(p, 1n+j, Xd.Hunk{h1, h2, c1, c2} <> t, side), ones(p), mask_in(p, 1n+j, side, h1, h2, c1, c2, t, le_step(Spec.pick(side, h1, h2), j, lo), hi2)))

def mask_take(+c: Nat, +n: Nat, +j: Nat, +s: List<&2, Xd.Hunk>, +side: Bool) ->
  {Spec.mask_go(Nat.add(c, n), j, s, side) == List.append(&2, Bool, Spec.mask_go(c, j, s, side), Spec.mask_go(n, Nat.add(j, c), s, side)) : List<&2, Bool>}:
  match c:
    case 0n:
      %sy(Nat, Nat.add(j, 0n), j, add_zero(j)) : {Spec.mask_go(n, j, s, side) == Spec.mask_go(n, _, s, side) : List<&2, Bool>}
      {==}
    case 1n+p:
      %sy(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), add_succ(j, p)) : {Spec.covered(s, j, side) <> Spec.mask_go(Nat.add(p, n), 1n+j, s, side) == Spec.covered(s, j, side) <> List.append(&2, Bool, Spec.mask_go(p, 1n+j, s, side), Spec.mask_go(n, _, s, side)) : List<&2, Bool>}
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Spec.covered(s, j, side) <> z, Spec.mask_go(Nat.add(p, n), 1n+j, s, side), List.append(&2, Bool, Spec.mask_go(p, 1n+j, s, side), Spec.mask_go(n, 1n+Nat.add(j, p), s, side)), mask_take(p, n, 1n+j, s, side))

def appb_cong2(-a: List<&2, Bool>, -b: List<&2, Bool>, -c: List<&2, Bool>, -d: List<&2, Bool>, e1: {a == b : List<&2, Bool>}, e2: {c == d : List<&2, Bool>}) -> {List.append(&2, Bool, a, c) == List.append(&2, Bool, b, d) : List<&2, Bool>}:
  %e1 : {List.append(&2, Bool, a, c) == List.append(&2, Bool, _, d) : List<&2, Bool>}
  %e2 : {List.append(&2, Bool, a, c) == List.append(&2, Bool, a, _) : List<&2, Bool>}
  {==}

def mask_hunk(+side: Bool, +h1: Nat, +h2: Nat, +c1: Nat, +c2: Nat, +n: Nat, +t: List<&2, Xd.Hunk>, -r: List<&2, Bool>, ih: {Spec.mask_go(n, Nat.add(Spec.pick(side, h1, h2), Spec.pick(side, c1, c2)), t, side) == r : List<&2, Bool>}) ->
  {Spec.mask_go(Nat.add(Spec.pick(side, c1, c2), n), Spec.pick(side, h1, h2), Xd.Hunk{h1, h2, c1, c2} <> t, side) == List.append(&2, Bool, ones(Spec.pick(side, c1, c2)), r) : List<&2, Bool>}:
  +st = Spec.pick(side, h1, h2)
  +ct = Spec.pick(side, c1, c2)
  Equal.trans(List<&2, Bool>, Spec.mask_go(Nat.add(ct, n), st, Xd.Hunk{h1, h2, c1, c2} <> t, side), List.append(&2, Bool, Spec.mask_go(ct, st, Xd.Hunk{h1, h2, c1, c2} <> t, side), Spec.mask_go(n, Nat.add(st, ct), Xd.Hunk{h1, h2, c1, c2} <> t, side)), List.append(&2, Bool, ones(ct), r),
    mask_take(ct, n, st, Xd.Hunk{h1, h2, c1, c2} <> t, side),
    appb_cong2(Spec.mask_go(ct, st, Xd.Hunk{h1, h2, c1, c2} <> t, side), ones(ct), Spec.mask_go(n, Nat.add(st, ct), Xd.Hunk{h1, h2, c1, c2} <> t, side), r,
      mask_in(ct, st, side, h1, h2, c1, c2, t, le_refl(st), le_refl(Nat.add(st, ct))),
      Equal.trans(List<&2, Bool>, Spec.mask_go(n, Nat.add(st, ct), Xd.Hunk{h1, h2, c1, c2} <> t, side), Spec.mask_go(n, Nat.add(st, ct), t, side), r, mask_skip(n, Nat.add(st, ct), side, h1, h2, c1, c2, t, le_refl(Nat.add(st, ct))), ih)))

def Post(+H: List<&2, Xd.Hunk>, +g: Bool, +at1: Nat, +at2: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +ma: List<&2, Bool>, +mb: List<&2, Bool>, +N1: Nat, +N2: Nat) -> Type:
  {Spec.wf(H, g, at1, at2, N1, N2) == True{} : Bool}
    & ({Spec.apply(H, at1, A, at2, B) == B : List<&2, Nat>}
    & ({Spec.mask_go(List.length(&2, Bool, ma), at1, H, True{}) == ma : List<&2, Bool>}
    & ({Spec.mask_go(List.length(&2, Bool, mb), at2, H, False{}) == mb : List<&2, Bool>}
    & {Spec.cost(H) == Nat.add(Spec.changed(ma), Spec.changed(mb)) : Nat})))

def eqsub(+i1: Nat, +i2: Nat) -> {Nat.is_eq(Nat.sub(i1, i1), Nat.sub(i2, i2)) == True{} : Bool}:
  %sy(Nat, Nat.sub(i1, i1), 0n, sub_self(i1)) : {Nat.is_eq(_, Nat.sub(i2, i2)) == True{} : Bool}
  %sy(Nat, Nat.sub(i2, i2), 0n, sub_self(i2)) : {Nat.is_eq(0n, _) == True{} : Bool}
  {==}

def base2(+g: Bool, +i1: Nat, +i2: Nat, +N1: Nat, +N2: Nat, h1: {i1 == N1 : Nat}, h2: {i2 == N2 : Nat}) ->
  Post(Nil{}, g, i1, i2, Nil{}, Nil{}, Nil{}, Nil{}, N1, N2):
  %h1 : Post(Nil{}, g, i1, i2, Nil{}, Nil{}, Nil{}, Nil{}, _, N2)
  %h2 : Post(Nil{}, g, i1, i2, Nil{}, Nil{}, Nil{}, Nil{}, i1, _)
  (and_mk(Bool.and(Nat.is_le(i1, i1), Nat.is_le(i2, i2)), Nat.is_eq(Nat.sub(i1, i1), Nat.sub(i2, i2)), and_mk(Nat.is_le(i1, i1), Nat.is_le(i2, i2), le_refl(i1), le_refl(i2)), eqsub(i1, i2)), ({==}, ({==}, ({==}, {==}))))

def base(A: List<&2, Nat>, B: List<&2, Nat>, +g: Bool, +i1: Nat, +i2: Nat, +N1: Nat, +N2: Nat, e1: {0n == List.length(&2, Nat, A) : Nat}, e2: {0n == List.length(&2, Nat, B) : Nat}, en1: {Nat.add(i1, 0n) == N1 : Nat}, en2: {Nat.add(i2, 0n) == N2 : Nat}) ->
  Post(Nil{}, g, i1, i2, A, B, Nil{}, Nil{}, N1, N2):
  match A B:
    case Nil{} Nil{}:
      base2(g, i1, i2, N1, N2, Equal.trans(Nat, i1, Nat.add(i1, 0n), N1, sy(Nat, Nat.add(i1, 0n), i1, add_zero(i1)), en1), Equal.trans(Nat, i2, Nat.add(i2, 0n), N2, sy(Nat, Nat.add(i2, 0n), i2, add_zero(i2)), en2))
    case Nil{} _ <> u:
      absurd(Post(Nil{}, g, i1, i2, Nil{}, B, Nil{}, Nil{}, N1, N2), zn_empty(List.length(&2, Nat, u), e2))
    case _ <> t Nil{}:
      absurd(Post(Nil{}, g, i1, i2, A, Nil{}, Nil{}, Nil{}, N1, N2), zn_empty(List.length(&2, Nat, t), e1))
    case _ <> t _ <> _:
      absurd(Post(Nil{}, g, i1, i2, A, B, Nil{}, Nil{}, N1, N2), zn_empty(List.length(&2, Nat, t), e1))

def base_al(+A: List<&2, Nat>, +B: List<&2, Nat>, +g: Bool, +i1: Nat, +i2: Nat, +N1: Nat, +N2: Nat, al: Al(Nil{}, Nil{}, A, B), en1: {Nat.add(i1, 0n) == N1 : Nat}, en2: {Nat.add(i2, 0n) == N2 : Nat}) ->
  Post(Nil{}, g, i1, i2, A, B, Nil{}, Nil{}, N1, N2):
  match al:
    case (e1, (e2, _)):
      base(A, B, g, i1, i2, N1, N2, e1, e2, en1, en2)

def mask_ff(+n: Nat, +j: Nat, +H: List<&2, Xd.Hunk>, +side: Bool, -r: List<&2, Bool>, ec: {Spec.covered(H, j, side) == False{} : Bool}, em: {Spec.mask_go(n, 1n+j, H, side) == r : List<&2, Bool>}) ->
  {Spec.mask_go(1n+n, j, H, side) == False{} <> r : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, Spec.covered(H, j, side) <> Spec.mask_go(n, 1n+j, H, side), False{} <> Spec.mask_go(n, 1n+j, H, side), False{} <> r,
    Equal.cong(Bool, List<&2, Bool>, b => b <> Spec.mask_go(n, 1n+j, H, side), Spec.covered(H, j, side), False{}, ec),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, z => False{} <> z, Spec.mask_go(n, 1n+j, H, side), r, em))

def ff.go(+x: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +ta: List<&2, Bool>, +tb: List<&2, Bool>, +i1: Nat, +i2: Nat, +g: Bool, +N1: Nat, +N2: Nat, +H: List<&2, Xd.Hunk>,
  +w: {Spec.wf(H, True{}, 1n+i1, 1n+i2, N1, N2) == True{} : Bool}, +ap: {Spec.apply(H, 1n+i1, A, 1n+i2, B) == B : List<&2, Nat>},
  +m1: {Spec.mask_go(List.length(&2, Bool, ta), 1n+i1, H, True{}) == ta : List<&2, Bool>}, +m2: {Spec.mask_go(List.length(&2, Bool, tb), 1n+i2, H, False{}) == tb : List<&2, Bool>}, +cv: {Spec.cost(H) == Nat.add(Spec.changed(ta), Spec.changed(tb)) : Nat}) ->
  Post(H, g, i1, i2, x <> A, x <> B, False{} <> ta, False{} <> tb, N1, N2):
  (wf_shift(H, g, True{}, i1, i2, N1, N2, w),
    (Equal.trans(List<&2, Nat>, Spec.apply(H, i1, x <> A, i2, x <> B), x <> Spec.apply(H, 1n+i1, A, 1n+i2, B), x <> B, apply_shift(H, True{}, i1, i2, N1, N2, x, A, B, w), Equal.cong(List<&2, Nat>, List<&2, Nat>, z => x <> z, Spec.apply(H, 1n+i1, A, 1n+i2, B), B, ap)),
      (mask_ff(List.length(&2, Bool, ta), i1, H, True{}, ta, cov_false(H, True{}, 1n+i1, 1n+i2, N1, N2, i1, True{}, le_refl(1n+i1), w), m1),
        (mask_ff(List.length(&2, Bool, tb), i2, H, False{}, tb, cov_false(H, True{}, 1n+i1, 1n+i2, N1, N2, i2, False{}, le_refl(1n+i2), w), m2), cv))))

def ff.p(+x: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +ta: List<&2, Bool>, +tb: List<&2, Bool>, +i1: Nat, +i2: Nat, +g: Bool, +N1: Nat, +N2: Nat, +H: List<&2, Xd.Hunk>, ih: Post(H, True{}, 1n+i1, 1n+i2, A, B, ta, tb, N1, N2)) ->
  Post(H, g, i1, i2, x <> A, x <> B, False{} <> ta, False{} <> tb, N1, N2):
  match ih:
    case (w, (ap, (m1, (m2, cv)))):
      ff.go(x, A, B, ta, tb, i1, i2, g, N1, N2, H, w, ap, m1, m2, cv)

def ff(+x: Nat, +y: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +ta: List<&2, Bool>, +tb: List<&2, Bool>, +i1: Nat, +i2: Nat, +g: Bool, +N1: Nat, +N2: Nat, +H: List<&2, Xd.Hunk>, exy: {x == y : Nat}, ih: Post(H, True{}, 1n+i1, 1n+i2, A, B, ta, tb, N1, N2)) ->
  Post(H, g, i1, i2, x <> A, y <> B, False{} <> ta, False{} <> tb, N1, N2):
  %exy : Post(H, g, i1, i2, x <> A, _ <> B, False{} <> ta, False{} <> tb, N1, N2)
  ff.p(x, A, B, ta, tb, i1, i2, g, N1, N2, H, ih)

def take0(xs: List<&2, Nat>) -> {List.take(&2, Nat, xs, 0n) == Nil{} : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

def drop0(xs: List<&2, Nat>) -> {List.drop(&2, Nat, xs, 0n) == xs : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

def hk.ap(+i1: Nat, +i2: Nat, +T: Nat, +U: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +H: List<&2, Xd.Hunk>, ap: {Spec.apply(H, Nat.add(i1, T), List.drop(&2, Nat, A, T), Nat.add(i2, U), List.drop(&2, Nat, B, U)) == List.drop(&2, Nat, B, U) : List<&2, Nat>}) ->
  {Ap(0n, 0n, H, i1, i2, T, U, A, B) == B : List<&2, Nat>}:
  %sy(List<&2, Nat>, List.take(&2, Nat, A, 0n), Nil{}, take0(A)) : {List.append(&2, Nat, _, List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, 0n), U), Spec.apply(H, Nat.add(i1, T), List.drop(&2, Nat, A, T), Nat.add(i2, U), List.drop(&2, Nat, B, U)))) == B : List<&2, Nat>}
  %sy(List<&2, Nat>, List.drop(&2, Nat, B, 0n), B, drop0(B)) : {List.append(&2, Nat, Nil{}, List.append(&2, Nat, List.take(&2, Nat, _, U), Spec.apply(H, Nat.add(i1, T), List.drop(&2, Nat, A, T), Nat.add(i2, U), List.drop(&2, Nat, B, U)))) == B : List<&2, Nat>}
  %sy(List<&2, Nat>, Spec.apply(H, Nat.add(i1, T), List.drop(&2, Nat, A, T), Nat.add(i2, U), List.drop(&2, Nat, B, U)), List.drop(&2, Nat, B, U), ap) : {List.append(&2, Nat, Nil{}, List.append(&2, Nat, List.take(&2, Nat, B, U), _)) == B : List<&2, Nat>}
  take_drop(B, U)

def hk.apply(+i1: Nat, +i2: Nat, +T: Nat, +U: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +H: List<&2, Xd.Hunk>, ap: {Spec.apply(H, Nat.add(i1, T), List.drop(&2, Nat, A, T), Nat.add(i2, U), List.drop(&2, Nat, B, U)) == List.drop(&2, Nat, B, U) : List<&2, Nat>}) ->
  {Ap(Nat.sub(i1, i1), Nat.sub(i2, i2), H, i1, i2, T, U, A, B) == B : List<&2, Nat>}:
  %sy(Nat, Nat.sub(i1, i1), 0n, sub_self(i1)) : {Ap(_, Nat.sub(i2, i2), H, i1, i2, T, U, A, B) == B : List<&2, Nat>}
  %sy(Nat, Nat.sub(i2, i2), 0n, sub_self(i2)) : {Ap(0n, _, H, i1, i2, T, U, A, B) == B : List<&2, Nat>}
  hk.ap(i1, i2, T, U, A, B, H, ap)

def hk.m(+i1: Nat, +ma: List<&2, Bool>, +i2: Nat, +U: Nat, +H: List<&2, Xd.Hunk>, m1: {Spec.mask_go(List.length(&2, Bool, rs(ma)), Nat.add(i1, tr(ma)), H, True{}) == rs(ma) : List<&2, Bool>}) ->
  {Spec.mask_go(List.length(&2, Bool, ma), i1, Xd.Hunk{i1, i2, tr(ma), U} <> H, True{}) == ma : List<&2, Bool>}:
  %sy(Nat, List.length(&2, Bool, ma), Nat.add(tr(ma), List.length(&2, Bool, rs(ma))), len_tr(ma)) : {Spec.mask_go(_, i1, Xd.Hunk{i1, i2, tr(ma), U} <> H, True{}) == ma : List<&2, Bool>}
  %sy(List<&2, Bool>, ma, List.append(&2, Bool, ones(tr(ma)), rs(ma)), tr_split(ma)) : {Spec.mask_go(Nat.add(tr(ma), List.length(&2, Bool, rs(ma))), i1, Xd.Hunk{i1, i2, tr(ma), U} <> H, True{}) == _ : List<&2, Bool>}
  mask_hunk(True{}, i1, i2, tr(ma), U, List.length(&2, Bool, rs(ma)), H, rs(ma), m1)

def hk.n(+i2: Nat, +mb: List<&2, Bool>, +i1: Nat, +T: Nat, +H: List<&2, Xd.Hunk>, m2: {Spec.mask_go(List.length(&2, Bool, rs(mb)), Nat.add(i2, tr(mb)), H, False{}) == rs(mb) : List<&2, Bool>}) ->
  {Spec.mask_go(List.length(&2, Bool, mb), i2, Xd.Hunk{i1, i2, T, tr(mb)} <> H, False{}) == mb : List<&2, Bool>}:
  %sy(Nat, List.length(&2, Bool, mb), Nat.add(tr(mb), List.length(&2, Bool, rs(mb))), len_tr(mb)) : {Spec.mask_go(_, i2, Xd.Hunk{i1, i2, T, tr(mb)} <> H, False{}) == mb : List<&2, Bool>}
  %sy(List<&2, Bool>, mb, List.append(&2, Bool, ones(tr(mb)), rs(mb)), tr_split(mb)) : {Spec.mask_go(Nat.add(tr(mb), List.length(&2, Bool, rs(mb))), i2, Xd.Hunk{i1, i2, T, tr(mb)} <> H, False{}) == _ : List<&2, Bool>}
  mask_hunk(False{}, i1, i2, T, tr(mb), List.length(&2, Bool, rs(mb)), H, rs(mb), m2)

def add_assoc(a: Nat, -b: Nat, -c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), add_assoc(p, b, c))

def add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      sy(Nat, Nat.add(b, 0n), b, add_zero(b))
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, b), Nat.add(b, p), add_comm(p, b)),
        sy(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add_succ(b, p)))

def add_rearr(+T: Nat, +U: Nat, +CA: Nat, +CB: Nat) -> {Nat.add(Nat.add(T, U), Nat.add(CA, CB)) == Nat.add(Nat.add(T, CA), Nat.add(U, CB)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(T, U), Nat.add(CA, CB)), Nat.add(T, Nat.add(U, Nat.add(CA, CB))), Nat.add(Nat.add(T, CA), Nat.add(U, CB)),
    add_assoc(T, U, Nat.add(CA, CB)),
    Equal.trans(Nat, Nat.add(T, Nat.add(U, Nat.add(CA, CB))), Nat.add(T, Nat.add(CA, Nat.add(U, CB))), Nat.add(Nat.add(T, CA), Nat.add(U, CB)),
      Equal.cong(Nat, Nat, z => Nat.add(T, z), Nat.add(U, Nat.add(CA, CB)), Nat.add(CA, Nat.add(U, CB)),
        Equal.trans(Nat, Nat.add(U, Nat.add(CA, CB)), Nat.add(Nat.add(U, CA), CB), Nat.add(CA, Nat.add(U, CB)),
          sy(Nat, Nat.add(Nat.add(U, CA), CB), Nat.add(U, Nat.add(CA, CB)), add_assoc(U, CA, CB)),
          Equal.trans(Nat, Nat.add(Nat.add(U, CA), CB), Nat.add(Nat.add(CA, U), CB), Nat.add(CA, Nat.add(U, CB)),
            Equal.cong(Nat, Nat, z => Nat.add(z, CB), Nat.add(U, CA), Nat.add(CA, U), add_comm(U, CA)),
            add_assoc(CA, U, CB)))),
      sy(Nat, Nat.add(Nat.add(T, CA), Nat.add(U, CB)), Nat.add(T, Nat.add(CA, Nat.add(U, CB))), add_assoc(T, CA, Nat.add(U, CB)))))

def ch_tr(+m: List<&2, Bool>) -> {Spec.changed(m) == Nat.add(tr(m), Spec.changed(rs(m))) : Nat}:
  match m:
    case True{} <> +t:
      Equal.cong(Nat, Nat, n => 1n+n, Spec.changed(t), Nat.add(tr(t), Spec.changed(rs(t))), ch_tr(t))
    case False{} <> _:
      {==}
    case Nil{}:
      {==}

def hk_cost(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +H: List<&2, Xd.Hunk>, cv: {Spec.cost(H) == Nat.add(Spec.changed(rs(ma)), Spec.changed(rs(mb))) : Nat}) ->
  {Nat.add(Nat.add(tr(ma), tr(mb)), Spec.cost(H)) == Nat.add(Spec.changed(ma), Spec.changed(mb)) : Nat}:
  +CA = Spec.changed(rs(ma))
  +CB = Spec.changed(rs(mb))
  %sy(Nat, Spec.cost(H), Nat.add(CA, CB), cv) : {Nat.add(Nat.add(tr(ma), tr(mb)), _) == Nat.add(Spec.changed(ma), Spec.changed(mb)) : Nat}
  %sy(Nat, Spec.changed(ma), Nat.add(tr(ma), CA), ch_tr(ma)) : {Nat.add(Nat.add(tr(ma), tr(mb)), Nat.add(CA, CB)) == Nat.add(_, Spec.changed(mb)) : Nat}
  %sy(Nat, Spec.changed(mb), Nat.add(tr(mb), CB), ch_tr(mb)) : {Nat.add(Nat.add(tr(ma), tr(mb)), Nat.add(CA, CB)) == Nat.add(Nat.add(tr(ma), CA), _) : Nat}
  add_rearr(tr(ma), tr(mb), CA, CB)

def hk.go(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +A: List<&2, Nat>, +B: List<&2, Nat>, +i1: Nat, +i2: Nat, +N1: Nat, +N2: Nat, +H: List<&2, Xd.Hunk>,
  w: {Spec.wf(H, False{}, Nat.add(i1, tr(ma)), Nat.add(i2, tr(mb)), N1, N2) == True{} : Bool},
  ap: {Spec.apply(H, Nat.add(i1, tr(ma)), List.drop(&2, Nat, A, tr(ma)), Nat.add(i2, tr(mb)), List.drop(&2, Nat, B, tr(mb))) == List.drop(&2, Nat, B, tr(mb)) : List<&2, Nat>},
  m1: {Spec.mask_go(List.length(&2, Bool, rs(ma)), Nat.add(i1, tr(ma)), H, True{}) == rs(ma) : List<&2, Bool>},
  m2: {Spec.mask_go(List.length(&2, Bool, rs(mb)), Nat.add(i2, tr(mb)), H, False{}) == rs(mb) : List<&2, Bool>},
  pos: {Nat.is_le(1n, Nat.add(tr(ma), tr(mb))) == True{} : Bool},
  cv: {Spec.cost(H) == Nat.add(Spec.changed(rs(ma)), Spec.changed(rs(mb))) : Nat}) ->
  Post(Xd.Hunk{i1, i2, tr(ma), tr(mb)} <> H, True{}, i1, i2, A, B, ma, mb, N1, N2):
  (wf_mk(Nat.is_le(i1, i1), Nat.is_le(i2, i2), Nat.is_eq(Nat.sub(i1, i1), Nat.sub(i2, i2)), Bool.or(True{}, Nat.is_lt(i1, i1)), Nat.is_le(1n, Nat.add(tr(ma), tr(mb))), Spec.wf(H, False{}, Nat.add(i1, tr(ma)), Nat.add(i2, tr(mb)), N1, N2),
      le_refl(i1), le_refl(i2), eqsub(i1, i2), {==}, pos, w),
    (hk.apply(i1, i2, tr(ma), tr(mb), A, B, H, ap),
      (hk.m(i1, ma, i2, tr(mb), H, m1), (hk.n(i2, mb, i1, tr(ma), H, m2), hk_cost(ma, mb, H, cv)))))

def hk.p(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +A: List<&2, Nat>, +B: List<&2, Nat>, +i1: Nat, +i2: Nat, +N1: Nat, +N2: Nat, +H: List<&2, Xd.Hunk>,
  ih: Post(H, False{}, Nat.add(i1, tr(ma)), Nat.add(i2, tr(mb)), List.drop(&2, Nat, A, tr(ma)), List.drop(&2, Nat, B, tr(mb)), rs(ma), rs(mb), N1, N2),
  pos: {Nat.is_le(1n, Nat.add(tr(ma), tr(mb))) == True{} : Bool}) ->
  Post(Xd.Hunk{i1, i2, tr(ma), tr(mb)} <> H, True{}, i1, i2, A, B, ma, mb, N1, N2):
  match ih:
    case (w, (ap, (m1, (m2, cv)))):
      hk.go(ma, mb, A, B, i1, i2, N1, N2, H, w, ap, m1, m2, pos, cv)

def en_next(+i: Nat, +m: List<&2, Bool>, -N: Nat, en: {Nat.add(i, List.length(&2, Bool, m)) == N : Nat}) -> {Nat.add(Nat.add(i, tr(m)), List.length(&2, Bool, rs(m))) == N : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(i, tr(m)), List.length(&2, Bool, rs(m))), Nat.add(i, Nat.add(tr(m), List.length(&2, Bool, rs(m)))), N,
    add_assoc(i, tr(m), List.length(&2, Bool, rs(m))),
    Equal.trans(Nat, Nat.add(i, Nat.add(tr(m), List.length(&2, Bool, rs(m)))), Nat.add(i, List.length(&2, Bool, m)), N,
      Equal.cong(Nat, Nat, z => Nat.add(i, z), Nat.add(tr(m), List.length(&2, Bool, rs(m))), List.length(&2, Bool, m), sy(Nat, List.length(&2, Bool, m), Nat.add(tr(m), List.length(&2, Bool, rs(m))), len_tr(m))),
      en))

def dbl_le(+a: Nat, +b: Nat, h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_le(2n+Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      ex_ft({Nat.is_le(2n+Nat.double(0n), Nat.double(0n)) == True{} : Bool}, h)
    case 1n+p 0n:
      ex_ft({Nat.is_le(2n+Nat.double(1n+p), Nat.double(0n)) == True{} : Bool}, h)
    case 0n 1n+q:
      le_zero(Nat.double(q))
    case 1n+p 1n+q:
      dbl_le(p, q, h)

def al_run.go(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +A: List<&2, Nat>, +B: List<&2, Nat>, -e3: Unit, +u1: {um(A, ma) == um(List.drop(&2, Nat, A, tr(ma)), rs(ma)) : List<&2, Nat>}, +l1: {List.length(&2, Bool, rs(ma)) == List.length(&2, Nat, List.drop(&2, Nat, A, tr(ma))) : Nat},
  +u2: {um(B, mb) == um(List.drop(&2, Nat, B, tr(mb)), rs(mb)) : List<&2, Nat>}, +l2: {List.length(&2, Bool, rs(mb)) == List.length(&2, Nat, List.drop(&2, Nat, B, tr(mb))) : Nat},
  +e: {um(A, ma) == um(B, mb) : List<&2, Nat>}) ->
  Al(rs(ma), rs(mb), List.drop(&2, Nat, A, tr(ma)), List.drop(&2, Nat, B, tr(mb))):
  (l1, (l2, Equal.trans(List<&2, Nat>, um(List.drop(&2, Nat, A, tr(ma)), rs(ma)), um(A, ma), um(List.drop(&2, Nat, B, tr(mb)), rs(mb)),
    sy(List<&2, Nat>, um(A, ma), um(List.drop(&2, Nat, A, tr(ma)), rs(ma)), u1),
    Equal.trans(List<&2, Nat>, um(A, ma), um(B, mb), um(List.drop(&2, Nat, B, tr(mb)), rs(mb)), e, u2))))

def al_run.u(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +A: List<&2, Nat>, +B: List<&2, Nat>, +e: {um(A, ma) == um(B, mb) : List<&2, Nat>},
  w1: {um(A, ma) == um(List.drop(&2, Nat, A, tr(ma)), rs(ma)) : List<&2, Nat>} & {List.length(&2, Bool, rs(ma)) == List.length(&2, Nat, List.drop(&2, Nat, A, tr(ma))) : Nat},
  w2: {um(B, mb) == um(List.drop(&2, Nat, B, tr(mb)), rs(mb)) : List<&2, Nat>} & {List.length(&2, Bool, rs(mb)) == List.length(&2, Nat, List.drop(&2, Nat, B, tr(mb))) : Nat}) ->
  Al(rs(ma), rs(mb), List.drop(&2, Nat, A, tr(ma)), List.drop(&2, Nat, B, tr(mb))):
  match w1:
    case (u1, l1):
      match w2:
        case (u2, l2):
          al_run.go(ma, mb, A, B, Unit{}, u1, l1, u2, l2, e)

def al_run(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +A: List<&2, Nat>, +B: List<&2, Nat>, h: Al(ma, mb, A, B)) -> Al(rs(ma), rs(mb), List.drop(&2, Nat, A, tr(ma)), List.drop(&2, Nat, B, tr(mb))):
  match h:
    case (e1, (e2, e3)):
      al_run.u(ma, mb, A, B, e3, um_run(ma, A, e1), um_run(mb, B, e2))

def fuel_h(+Sp: Nat, +S: Nat, +q: Nat, lt: {Nat.is_le(1n+Sp, S) == True{} : Bool}, fuel: {Nat.is_le(Nat.double(S), 1n+q) == True{} : Bool}) -> {Nat.is_le(1n+Nat.double(Sp), q) == True{} : Bool}:
  le_trans(2n+Nat.double(Sp), Nat.double(S), 1n+q, dbl_le(Sp, S, lt), fuel)

def hkc(+q: Nat, +ma: List<&2, Bool>, +mb: List<&2, Bool>, +A: List<&2, Nat>, +B: List<&2, Nat>, +i1: Nat, +i2: Nat, +g: Bool, +N1: Nat, +N2: Nat, h: Al(ma, mb, A, B),
  fuel: {Nat.is_le(Nat.double(Nat.add(List.length(&2, Bool, ma), List.length(&2, Bool, mb))), 1n+q) == True{} : Bool},
  hg: {g == True{} : Bool}, pos: {Nat.is_le(1n, Nat.add(tr(ma), tr(mb))) == True{} : Bool},
  lt: {Nat.is_le(1n+Nat.add(List.length(&2, Bool, rs(ma)), List.length(&2, Bool, rs(mb))), Nat.add(List.length(&2, Bool, ma), List.length(&2, Bool, mb))) == True{} : Bool},
  en1: {Nat.add(i1, List.length(&2, Bool, ma)) == N1 : Nat}, en2: {Nat.add(i2, List.length(&2, Bool, mb)) == N2 : Nat},
  ih: Al(rs(ma), rs(mb), List.drop(&2, Nat, A, tr(ma)), List.drop(&2, Nat, B, tr(mb))) ->
    {Nat.is_le(1n+Nat.double(Nat.add(List.length(&2, Bool, rs(ma)), List.length(&2, Bool, rs(mb)))), q) == True{} : Bool} ->
    {Bool.and(pl(rs(ma)), pl(rs(mb))) == True{} : Bool} ->
    {Nat.add(Nat.add(i1, tr(ma)), List.length(&2, Bool, rs(ma))) == N1 : Nat} ->
    {Nat.add(Nat.add(i2, tr(mb)), List.length(&2, Bool, rs(mb))) == N2 : Nat} ->
    Post(gen(q, Xd.BGo{rs(ma), rs(mb), Nat.add(i1, tr(ma)), Nat.add(i2, tr(mb))}), False{}, Nat.add(i1, tr(ma)), Nat.add(i2, tr(mb)), List.drop(&2, Nat, A, tr(ma)), List.drop(&2, Nat, B, tr(mb)), rs(ma), rs(mb), N1, N2)) ->
  Post(gen(1n+q, Xd.BHunk{Xd.run_of(ma, 0n), Xd.run_of(mb, 0n), i1, i2}), g, i1, i2, A, B, ma, mb, N1, N2):
  %sy(Bool, g, True{}, hg) : Post(gen(1n+q, Xd.BHunk{Xd.run_of(ma, 0n), Xd.run_of(mb, 0n), i1, i2}), _, i1, i2, A, B, ma, mb, N1, N2)
  %sy(Xd.Rn, Xd.run_of(ma, 0n), Xd.Rn{tr(ma), rs(ma)}, run0(ma)) : Post(gen(1n+q, Xd.BHunk{_, Xd.run_of(mb, 0n), i1, i2}), True{}, i1, i2, A, B, ma, mb, N1, N2)
  %sy(Xd.Rn, Xd.run_of(mb, 0n), Xd.Rn{tr(mb), rs(mb)}, run0(mb)) : Post(gen(1n+q, Xd.BHunk{Xd.Rn{tr(ma), rs(ma)}, _, i1, i2}), True{}, i1, i2, A, B, ma, mb, N1, N2)
  hk.p(ma, mb, A, B, i1, i2, N1, N2, gen(q, Xd.BGo{rs(ma), rs(mb), Nat.add(i1, tr(ma)), Nat.add(i2, tr(mb))}),
    ih(al_run(ma, mb, A, B, h), fuel_h(Nat.add(List.length(&2, Bool, rs(ma)), List.length(&2, Bool, rs(mb))), Nat.add(List.length(&2, Bool, ma), List.length(&2, Bool, mb)), q, lt, fuel), and_mk(pl(rs(ma)), pl(rs(mb)), pl_rs(ma), pl_rs(mb)), en_next(i1, ma, N1, en1), en_next(i2, mb, N2, en2)),
    pos)

def post_cast(+H: List<&2, Xd.Hunk>, +A: List<&2, Nat>, +B: List<&2, Nat>, +ta: List<&2, Bool>, +tb: List<&2, Bool>, +i1: Nat, +i2: Nat, +N1: Nat, +N2: Nat, p: Post(H, True{}, Nat.add(i1, 1n), Nat.add(i2, 1n), A, B, ta, tb, N1, N2)) ->
  Post(H, True{}, 1n+i1, 1n+i2, A, B, ta, tb, N1, N2):
  %add1(i1) : Post(H, True{}, _, 1n+i2, A, B, ta, tb, N1, N2)
  %add1(i2) : Post(H, True{}, Nat.add(i1, 1n), _, A, B, ta, tb, N1, N2)
  p

def hd0(l: List<&2, Nat>) -> Nat:
  match l:
    case Nil{}:
      0n
    case h <> _:
      h

def tl0(l: List<&2, Nat>) -> List<&2, Nat>:
  match l:
    case Nil{}:
      Nil{}
    case _ <> t:
      t

def cons_head(-x: Nat, -y: Nat, -t: List<&2, Nat>, -u: List<&2, Nat>, e: {x <> t == y <> u : List<&2, Nat>}) -> {x == y : Nat}:
  Equal.cong(List<&2, Nat>, Nat, l => hd0(l), x <> t, y <> u, e)

def cons_tail(-x: Nat, -y: Nat, -t: List<&2, Nat>, -u: List<&2, Nat>, e: {x <> t == y <> u : List<&2, Nat>}) -> {t == u : List<&2, Nat>}:
  Equal.cong(List<&2, Nat>, List<&2, Nat>, l => tl0(l), x <> t, y <> u, e)

def ff_c.go(+x: Nat, +y: Nat, +A2: List<&2, Nat>, +B2: List<&2, Nat>, +ta: List<&2, Bool>, +tb: List<&2, Bool>, +i1: Nat, +i2: Nat, +g: Bool, +N1: Nat, +N2: Nat, +H: List<&2, Xd.Hunk>,
  +e1: {1n+List.length(&2, Bool, ta) == 1n+List.length(&2, Nat, A2) : Nat}, +e2: {1n+List.length(&2, Bool, tb) == 1n+List.length(&2, Nat, B2) : Nat}, +e3: {x <> um(A2, ta) == y <> um(B2, tb) : List<&2, Nat>},
  ih: Al(ta, tb, A2, B2) -> Post(H, True{}, Nat.add(i1, 1n), Nat.add(i2, 1n), A2, B2, ta, tb, N1, N2)) ->
  Post(H, g, i1, i2, x <> A2, y <> B2, False{} <> ta, False{} <> tb, N1, N2):
  ff(x, y, A2, B2, ta, tb, i1, i2, g, N1, N2, H, cons_head(x, y, um(A2, ta), um(B2, tb), e3),
    post_cast(H, A2, B2, ta, tb, i1, i2, N1, N2, ih((succ_inj(List.length(&2, Bool, ta), List.length(&2, Nat, A2), e1), (succ_inj(List.length(&2, Bool, tb), List.length(&2, Nat, B2), e2), cons_tail(x, y, um(A2, ta), um(B2, tb), e3))))))

def ff_c(A: List<&2, Nat>, B: List<&2, Nat>, +ta: List<&2, Bool>, +tb: List<&2, Bool>, +i1: Nat, +i2: Nat, +g: Bool, +N1: Nat, +N2: Nat, +H: List<&2, Xd.Hunk>, h: Al(False{} <> ta, False{} <> tb, A, B),
  ih: @A2:List<&2, Nat> -> @B2:List<&2, Nat> -> Al(ta, tb, A2, B2) -> Post(H, True{}, Nat.add(i1, 1n), Nat.add(i2, 1n), A2, B2, ta, tb, N1, N2)) ->
  Post(H, g, i1, i2, A, B, False{} <> ta, False{} <> tb, N1, N2):
  match A B:
    case Nil{} _:
      match h:
        case (e1, _):
          absurd(Post(H, g, i1, i2, Nil{}, B, False{} <> ta, False{} <> tb, N1, N2), nz_empty(List.length(&2, Bool, ta), e1))
    case _ <> _ Nil{}:
      match h:
        case (_, (e2, _)):
          absurd(Post(H, g, i1, i2, A, Nil{}, False{} <> ta, False{} <> tb, N1, N2), nz_empty(List.length(&2, Bool, tb), e2))
    case +x <> +A2 +y <> +B2:
      match h:
        case (e1, (e2, e3)):
          ff_c.go(x, y, A2, B2, ta, tb, i1, i2, g, N1, N2, H, e1, e2, e3, ih(A2, B2))

def um_nil(A: List<&2, Nat>) -> {um(A, Nil{}) == Nil{} : List<&2, Nat>}:
  match A:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

def nc_disc(l: List<&2, Nat>) -> Type:
  match l:
    case Nil{}:
      Unit
    case _ <> _:
      Empty

def nil_cons(-x: Nat, -t: List<&2, Nat>, e: {Nil{} == x <> t : List<&2, Nat>}) -> Empty:
  %e : nc_disc(_)
  Unit{}

def clash1(+A: List<&2, Nat>, B: List<&2, Nat>, +tb: List<&2, Bool>, h: Al(Nil{}, False{} <> tb, A, B)) -> Empty:
  match B:
    case Nil{}:
      match h:
        case (_, (e2, _)):
          nz_empty(List.length(&2, Bool, tb), e2)
    case +y <> +u:
      match h:
        case (_, (_, e3)):
          nil_cons(y, um(u, tb), Equal.trans(List<&2, Nat>, Nil{}, um(A, Nil{}), y <> um(u, tb), sy(List<&2, Nat>, um(A, Nil{}), Nil{}, um_nil(A)), e3))

def clash2(A: List<&2, Nat>, +B: List<&2, Nat>, +ta: List<&2, Bool>, h: Al(False{} <> ta, Nil{}, A, B)) -> Empty:
  match A:
    case Nil{}:
      match h:
        case (e1, _):
          nz_empty(List.length(&2, Bool, ta), e1)
    case +x <> +t:
      match h:
        case (_, (_, e3)):
          nil_cons(x, um(t, ta), Equal.sym(List<&2, Nat>, x <> um(t, ta), Nil{}, Equal.trans(List<&2, Nat>, x <> um(t, ta), um(B, Nil{}), Nil{}, e3, um_nil(B))))

def fuel_ff.lt(+lta: Nat, +ltb: Nat) -> {Nat.is_le(Nat.add(lta, ltb), Nat.add(lta, 1n+ltb)) == True{} : Bool}:
  %sy(Nat, Nat.add(lta, 1n+ltb), 1n+Nat.add(lta, ltb), add_succ(lta, ltb)) : {Nat.is_le(Nat.add(lta, ltb), _) == True{} : Bool}
  le_succ(Nat.add(lta, ltb))

def lt_ft(+lta: Nat, +rsp: Nat, +lt: Nat, h: {Nat.is_le(rsp, lt) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(lta, rsp), Nat.add(lta, 1n+lt)) == True{} : Bool}:
  %sy(Nat, Nat.add(lta, 1n+lt), 1n+Nat.add(lta, lt), add_succ(lta, lt)) : {Nat.is_le(1n+Nat.add(lta, rsp), _) == True{} : Bool}
  le_mono(lta, lta, rsp, lt, le_refl(lta), h)


def fuel_ff(+lta: Nat, +ltb: Nat, +p: Nat, h: {Nat.is_le(Nat.double(Nat.add(1n+lta, 1n+ltb)), p) == True{} : Bool}) -> {Nat.is_le(1n+Nat.double(Nat.add(lta, ltb)), p) == True{} : Bool}:
  +Sp = Nat.add(lta, ltb)
  +lt = {fuel_ff.lt(lta, ltb) : {Nat.is_le(1n+Sp, Nat.add(1n+lta, 1n+ltb)) == True{} : Bool}}
  le_trans(1n+Nat.double(Sp), 2n+Nat.double(Sp), p, le_succ(Nat.double(Sp)), le_trans(2n+Nat.double(Sp), Nat.double(Nat.add(1n+lta, 1n+ltb)), p, dbl_le(Sp, Nat.add(1n+lta, 1n+ltb), lt), h))

def en_ff(+i: Nat, +t: List<&2, Bool>, -N: Nat, en: {Nat.add(i, 1n+List.length(&2, Bool, t)) == N : Nat}) -> {Nat.add(Nat.add(i, 1n), List.length(&2, Bool, t)) == N : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(i, 1n), List.length(&2, Bool, t)), Nat.add(i, 1n+List.length(&2, Bool, t)), N, add_one_left(i, List.length(&2, Bool, t)), en)

def or_f_true(g: Bool, e: {Bool.or(g, False{}) == True{} : Bool}) -> {g == True{} : Bool}:
  match g:
    case True{}:
      {==}
    case False{}:
      e

def rs_le(+m: List<&2, Bool>) -> {Nat.is_le(List.length(&2, Bool, rs(m)), List.length(&2, Bool, m)) == True{} : Bool}:
  match m:
    case True{} <> +t:
      le_step(List.length(&2, Bool, rs(t)), List.length(&2, Bool, t), rs_le(t))
    case False{} <> +t:
      le_refl(List.length(&2, Bool, t))
    case Nil{}:
      {==}

def thm_one(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +A: List<&2, Nat>, +B: List<&2, Nat>, +i1: Nat, +i2: Nat, +g: Bool, +N1: Nat, +N2: Nat, h: Al(ma, mb, A, B),
  fuel: {Nat.is_le(1n+Nat.double(Nat.add(List.length(&2, Bool, ma), List.length(&2, Bool, mb))), 1n+0n) == True{} : Bool}, en1: {Nat.add(i1, List.length(&2, Bool, ma)) == N1 : Nat}, en2: {Nat.add(i2, List.length(&2, Bool, mb)) == N2 : Nat}) ->
  Post(gen(1n+0n, Xd.BGo{ma, mb, i1, i2}), g, i1, i2, A, B, ma, mb, N1, N2):
  match ma mb:
    case Nil{} Nil{}:
      base_al(A, B, g, i1, i2, N1, N2, h, en1, en2)
    case Nil{} _ <> _:
      ex_ft(Post(gen(1n+0n, Xd.BGo{Nil{}, mb, i1, i2}), g, i1, i2, A, B, Nil{}, mb, N1, N2), fuel)
    case _ <> _ Nil{}:
      ex_ft(Post(gen(1n+0n, Xd.BGo{ma, Nil{}, i1, i2}), g, i1, i2, A, B, ma, Nil{}, N1, N2), fuel)
    case _ <> _ _ <> _:
      ex_ft(Post(gen(1n+0n, Xd.BGo{ma, mb, i1, i2}), g, i1, i2, A, B, ma, mb, N1, N2), fuel)

def thm(+f: Nat, +ma: List<&2, Bool>, +mb: List<&2, Bool>, +A: List<&2, Nat>, +B: List<&2, Nat>, +i1: Nat, +i2: Nat, +g: Bool, +N1: Nat, +N2: Nat, h: Al(ma, mb, A, B),
  +fuel: {Nat.is_le(1n+Nat.double(Nat.add(List.length(&2, Bool, ma), List.length(&2, Bool, mb))), f) == True{} : Bool},
  +pre: {Bool.or(g, Bool.and(pl(ma), pl(mb))) == True{} : Bool},
  +en1: {Nat.add(i1, List.length(&2, Bool, ma)) == N1 : Nat}, +en2: {Nat.add(i2, List.length(&2, Bool, mb)) == N2 : Nat}) ->
  Post(gen(f, Xd.BGo{ma, mb, i1, i2}), g, i1, i2, A, B, ma, mb, N1, N2):
  match f:
    case 0n:
      ex_ft(Post(gen(0n, Xd.BGo{ma, mb, i1, i2}), g, i1, i2, A, B, ma, mb, N1, N2), fuel)
    case 1n+p:
      match p:
        case 0n:
          thm_one(ma, mb, A, B, i1, i2, g, N1, N2, h, fuel, en1, en2)
        case 1n+q:
          match ma mb:
            case Nil{} Nil{}:
              base_al(A, B, g, i1, i2, N1, N2, h, en1, en2)
            case Nil{} False{} <> +tb:
              absurd(Post(gen(1n+1n+q, Xd.BGo{Nil{}, False{} <> tb, i1, i2}), g, i1, i2, A, B, Nil{}, False{} <> tb, N1, N2), clash1(A, B, tb, h))
            case False{} <> +ta Nil{}:
              absurd(Post(gen(1n+1n+q, Xd.BGo{False{} <> ta, Nil{}, i1, i2}), g, i1, i2, A, B, False{} <> ta, Nil{}, N1, N2), clash2(A, B, ta, h))
            case False{} <> +ta False{} <> +tb:
              ff_c(A, B, ta, tb, i1, i2, g, N1, N2, gen(1n+q, Xd.BGo{ta, tb, Nat.add(i1, 1n), Nat.add(i2, 1n)}), h,
                A2 => B2 => al => thm(1n+q, ta, tb, A2, B2, Nat.add(i1, 1n), Nat.add(i2, 1n), True{}, N1, N2, al, fuel_ff(List.length(&2, Bool, ta), List.length(&2, Bool, tb), 1n+q, fuel), {==}, en_ff(i1, ta, N1, en1), en_ff(i2, tb, N2, en2)))
            case Nil{} True{} <> +tb:
              hkc(q, Nil{}, True{} <> tb, A, B, i1, i2, g, N1, N2, h, fuel, or_f_true(g, pre), le_zero(tr(tb)), rs_le(tb), en1, en2,
                al => fl => pr => e1 => e2 => thm(q, rs(Nil{}), rs(True{} <> tb), List.drop(&2, Nat, A, 0n), List.drop(&2, Nat, B, 1n+tr(tb)), Nat.add(i1, 0n), Nat.add(i2, 1n+tr(tb)), False{}, N1, N2, al, fl, pr, e1, e2))
            case False{} <> +ta True{} <> +tb:
              hkc(q, False{} <> ta, True{} <> tb, A, B, i1, i2, g, N1, N2, h, fuel, or_f_true(g, pre), le_zero(tr(tb)), lt_ft(List.length(&2, Bool, ta), List.length(&2, Bool, rs(tb)), List.length(&2, Bool, tb), rs_le(tb)), en1, en2,
                al => fl => pr => e1 => e2 => thm(q, False{} <> ta, rs(tb), List.drop(&2, Nat, A, 0n), List.drop(&2, Nat, B, 1n+tr(tb)), Nat.add(i1, 0n), Nat.add(i2, 1n+tr(tb)), False{}, N1, N2, al, fl, pr, e1, e2))
            case True{} <> +ta Nil{}:
              hkc(q, True{} <> ta, Nil{}, A, B, i1, i2, g, N1, N2, h, fuel, or_f_true(g, pre), le_zero(Nat.add(tr(ta), 0n)), le_mono(List.length(&2, Bool, rs(ta)), List.length(&2, Bool, ta), 0n, 0n, rs_le(ta), {==}), en1, en2,
                al => fl => pr => e1 => e2 => thm(q, rs(ta), Nil{}, List.drop(&2, Nat, A, 1n+tr(ta)), List.drop(&2, Nat, B, 0n), Nat.add(i1, 1n+tr(ta)), Nat.add(i2, 0n), False{}, N1, N2, al, fl, pr, e1, e2))
            case True{} <> +ta False{} <> +tb:
              hkc(q, True{} <> ta, False{} <> tb, A, B, i1, i2, g, N1, N2, h, fuel, or_f_true(g, pre), le_zero(Nat.add(tr(ta), 0n)), le_mono(List.length(&2, Bool, rs(ta)), List.length(&2, Bool, ta), 1n+List.length(&2, Bool, tb), 1n+List.length(&2, Bool, tb), rs_le(ta), le_refl(List.length(&2, Bool, tb))), en1, en2,
                al => fl => pr => e1 => e2 => thm(q, rs(ta), False{} <> tb, List.drop(&2, Nat, A, 1n+tr(ta)), List.drop(&2, Nat, B, 0n), Nat.add(i1, 1n+tr(ta)), Nat.add(i2, 0n), False{}, N1, N2, al, fl, pr, e1, e2))
            case True{} <> +ta True{} <> +tb:
              hkc(q, True{} <> ta, True{} <> tb, A, B, i1, i2, g, N1, N2, h, fuel, or_f_true(g, pre), le_zero(Nat.add(tr(ta), 1n+tr(tb))), le_mono(List.length(&2, Bool, rs(ta)), List.length(&2, Bool, ta), List.length(&2, Bool, rs(tb)), 1n+List.length(&2, Bool, tb), rs_le(ta), le_step(List.length(&2, Bool, rs(tb)), List.length(&2, Bool, tb), rs_le(tb))), en1, en2,
                al => fl => pr => e1 => e2 => thm(q, rs(ta), rs(tb), List.drop(&2, Nat, A, 1n+tr(ta)), List.drop(&2, Nat, B, 1n+tr(tb)), Nat.add(i1, 1n+tr(ta)), Nat.add(i2, 1n+tr(tb)), False{}, N1, N2, al, fl, pr, e1, e2))

def fuel_top(S: Nat) -> {Nat.is_le(1n+Nat.double(S), Nat.double(Nat.add(S, 2n))) == True{} : Bool}:
  match S:
    case 0n:
      {==}
    case 1n+p:
      fuel_top(p)

def double_mul(+Y: Nat) -> {Nat.double(Y) == Nat.mul(2n, Y) : Nat}:
  match Y:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, 2n+Nat.double(p), 2n+Nat.add(p, Nat.add(p, 0n)), Nat.mul(2n, 1n+p),
        Equal.cong(Nat, Nat, n => 2n+n, Nat.double(p), Nat.add(p, Nat.add(p, 0n)), double_mul(p)),
        Equal.cong(Nat, Nat, n => 1n+n, 1n+Nat.add(p, Nat.add(p, 0n)), Nat.add(p, 1n+Nat.add(p, 0n)), sy(Nat, Nat.add(p, 1n+Nat.add(p, 0n)), 1n+Nat.add(p, Nat.add(p, 0n)), add_succ(p, Nat.add(p, 0n)))))

def same_eq(+x: List<&2, Nat>, +y: List<&2, Nat>, +h: {Spec.same_ids(x, y) == True{} : Bool}) -> {x == y : List<&2, Nat>}:
  match x y:
    case Nil{} Nil{}:
      {==}
    case Nil{} _ <> _:
      ex_ft({x == y : List<&2, Nat>}, h)
    case _ <> _ Nil{}:
      ex_ft({x == y : List<&2, Nat>}, h)
    case +a <> +t +b <> +u:
      %nat_eq(a, b, and_l(Nat.is_eq(a, b), Spec.same_ids(t, u), h)) : {a <> t == _ <> u : List<&2, Nat>}
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => a <> z, t, u, same_eq(t, u, and_r(Nat.is_eq(a, b), Spec.same_ids(t, u), h)))

def ids_rec(+a: List<&2, Xd.Rec>) -> {Spec.ids(a) == Xd.rec_ids(a) : List<&2, Nat>}:
  match a:
    case Nil{}:
      {==}
    case Xd.Rec{+i, _} <> +t:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => i <> z, Spec.ids(t), Xd.rec_ids(t), ids_rec(t))

def unm_ids(+a: List<&2, Xd.Rec>, +ma: List<&2, Bool>) -> {Spec.unmarked(a, ma) == um(Spec.ids(a), ma) : List<&2, Nat>}:
  Equal.trans(List<&2, Nat>, Spec.unmarked(a, ma), um(Xd.rec_ids(a), ma), um(Spec.ids(a), ma),
    unm_rec(a, ma),
    Equal.cong(List<&2, Nat>, List<&2, Nat>, z => um(z, ma), Xd.rec_ids(a), Spec.ids(a), sy(List<&2, Nat>, Spec.ids(a), Xd.rec_ids(a), ids_rec(a))))

def ids_len(+a: List<&2, Xd.Rec>) -> {List.length(&2, Nat, Spec.ids(a)) == List.length(&2, Xd.Rec, a) : Nat}:
  Equal.trans(Nat, List.length(&2, Nat, Spec.ids(a)), List.length(&2, Nat, Xd.rec_ids(a)), List.length(&2, Xd.Rec, a), Equal.cong(List<&2, Nat>, Nat, z => List.length(&2, Nat, z), Spec.ids(a), Xd.rec_ids(a), ids_rec(a)), rec_len(a))

def marks_cong(-x: List<&2, Bool>, -y: List<&2, Bool>, -ma: List<&2, Bool>, -mb: List<&2, Bool>, e1: {x == ma : List<&2, Bool>}, e2: {y == mb : List<&2, Bool>}) -> {Xd.Marks{x, y} == Xd.Marks{ma, mb} : Xd.Marks}:
  %e1 : {Xd.Marks{x, y} == Xd.Marks{_, mb} : Xd.Marks}
  %e2 : {Xd.Marks{x, y} == Xd.Marks{x, _} : Xd.Marks}
  {==}

def fa.marks(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +H: List<&2, Xd.Hunk>, e1: {List.length(&2, Bool, ma) == List.length(&2, Xd.Rec, a) : Nat}, e2: {List.length(&2, Bool, mb) == List.length(&2, Xd.Rec, b) : Nat},
  m1: {Spec.mask_go(List.length(&2, Bool, ma), 0n, H, True{}) == ma : List<&2, Bool>}, m2: {Spec.mask_go(List.length(&2, Bool, mb), 0n, H, False{}) == mb : List<&2, Bool>}) ->
  {Spec.script_marks(H, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == Xd.Marks{ma, mb} : Xd.Marks}:
  %e1 : {Xd.Marks{Spec.mask_go(_, 0n, H, True{}), Spec.mask_go(List.length(&2, Xd.Rec, b), 0n, H, False{})} == Xd.Marks{ma, mb} : Xd.Marks}
  %e2 : {Xd.Marks{Spec.mask_go(List.length(&2, Bool, ma), 0n, H, True{}), Spec.mask_go(_, 0n, H, False{})} == Xd.Marks{ma, mb} : Xd.Marks}
  marks_cong(Spec.mask_go(List.length(&2, Bool, ma), 0n, H, True{}), Spec.mask_go(List.length(&2, Bool, mb), 0n, H, False{}), ma, mb, m1, m2)

def fa.go2(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +H: List<&2, Xd.Hunk>, e1: {List.length(&2, Bool, ma) == List.length(&2, Xd.Rec, a) : Nat}, e2: {List.length(&2, Bool, mb) == List.length(&2, Xd.Rec, b) : Nat},
  w: {Spec.wf(H, True{}, 0n, 0n, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == True{} : Bool}, ap: {Spec.apply(H, 0n, Spec.ids(a), 0n, Spec.ids(b)) == Spec.ids(b) : List<&2, Nat>},
  m1: {Spec.mask_go(List.length(&2, Bool, ma), 0n, H, True{}) == ma : List<&2, Bool>}, m2: {Spec.mask_go(List.length(&2, Bool, mb), 0n, H, False{}) == mb : List<&2, Bool>}) ->
  Spec.Valid(H, a, b) & {Spec.script_marks(H, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == Xd.Marks{ma, mb} : Xd.Marks}:
  ((w, ap), fa.marks(ma, mb, a, b, H, e1, e2, m1, m2))

def fa.post(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +H: List<&2, Xd.Hunk>, e1: {List.length(&2, Bool, ma) == List.length(&2, Xd.Rec, a) : Nat}, e2: {List.length(&2, Bool, mb) == List.length(&2, Xd.Rec, b) : Nat}, p: Post(H, True{}, 0n, 0n, Spec.ids(a), Spec.ids(b), ma, mb, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b))) ->
  Spec.Valid(H, a, b) & {Spec.script_marks(H, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == Xd.Marks{ma, mb} : Xd.Marks}:
  match p:
    case (w, (ap, (m1, (m2, _)))):
      fa.go2(ma, mb, a, b, H, e1, e2, w, ap, m1, m2)

def cast_right(-a: Nat, -b: Nat, -c: Nat, e: {c == b : Nat}, h: {Nat.is_le(a, c) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  %e : {Nat.is_le(a, _) == True{} : Bool}
  h

def cast_to_mul(+S: Nat) -> {Nat.is_le(1n+Nat.double(S), Nat.mul(2n, Nat.add(S, 2n))) == True{} : Bool}:
  cast_right(1n+Nat.double(S), Nat.mul(2n, Nat.add(S, 2n)), Nat.double(Nat.add(S, 2n)), double_mul(Nat.add(S, 2n)), fuel_top(S))

def fa.go(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +e1: {List.length(&2, Bool, ma) == List.length(&2, Xd.Rec, a) : Nat}, +e2: {List.length(&2, Bool, mb) == List.length(&2, Xd.Rec, b) : Nat}, e3: {um(Spec.ids(a), ma) == um(Spec.ids(b), mb) : List<&2, Nat>}) ->
  Spec.Valid(Xd.build_script(Xd.Marks{ma, mb}), a, b) & {Spec.script_marks(Xd.build_script(Xd.Marks{ma, mb}), List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == Xd.Marks{ma, mb} : Xd.Marks}:
  +S = Nat.add(List.length(&2, Bool, ma), List.length(&2, Bool, mb))
  +F = Nat.mul(2n, Nat.add(S, 2n))
  %sy(List<&2, Xd.Hunk>, Xd.build_go(F, Xd.BGo{ma, mb, 0n, 0n}, Nil{}), gen(F, Xd.BGo{ma, mb, 0n, 0n}), gen_ok(F, Xd.BGo{ma, mb, 0n, 0n}, Nil{})) : Spec.Valid(_, a, b) & {Spec.script_marks(_, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == Xd.Marks{ma, mb} : Xd.Marks}
  fa.post(ma, mb, a, b, gen(F, Xd.BGo{ma, mb, 0n, 0n}), e1, e2,
    thm(F, ma, mb, Spec.ids(a), Spec.ids(b), 0n, 0n, True{}, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b),
      (Equal.trans(Nat, List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a), List.length(&2, Nat, Spec.ids(a)), e1, sy(Nat, List.length(&2, Nat, Spec.ids(a)), List.length(&2, Xd.Rec, a), ids_len(a))),
        (Equal.trans(Nat, List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b), List.length(&2, Nat, Spec.ids(b)), e2, sy(Nat, List.length(&2, Nat, Spec.ids(b)), List.length(&2, Xd.Rec, b), ids_len(b))), e3)),
      cast_to_mul(S), {==}, e1, e2))

def fa(m: Xd.Marks, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +valid: {Spec.marks_ok(m, a, b) == True{} : Bool}) ->
  Spec.Valid(Xd.build_script(m), a, b) & {Spec.script_marks(Xd.build_script(m), List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == m : Xd.Marks}:
  match m:
    case Xd.Marks{+ma, +mb}:
      +c1 = Nat.is_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a))
      +c2 = Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b))
      +c3 = Spec.same_ids(Spec.unmarked(a, ma), Spec.unmarked(b, mb))
      +h12 = {and_l(Bool.and(c1, c2), c3, valid) : {Bool.and(c1, c2) == True{} : Bool}}
      +h3 = {and_r(Bool.and(c1, c2), c3, valid) : {c3 == True{} : Bool}}
      fa.go(ma, mb, a, b, nat_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a), and_l(c1, c2, h12)), nat_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b), and_r(c1, c2, h12)),
        Equal.trans(List<&2, Nat>, um(Spec.ids(a), ma), Spec.unmarked(a, ma), um(Spec.ids(b), mb), sy(List<&2, Nat>, Spec.unmarked(a, ma), um(Spec.ids(a), ma), unm_ids(a, ma)),
          Equal.trans(List<&2, Nat>, Spec.unmarked(a, ma), Spec.unmarked(b, mb), um(Spec.ids(b), mb), same_eq(Spec.unmarked(a, ma), Spec.unmarked(b, mb), h3), unm_ids(b, mb))))

def Laws.build_faithful(a, b, marks, valid):
  fa(marks, a, b, valid)

# compact_preserves
# -----------------
# First: the lookup table of a file returns the right line.

def pw(k: Nat) -> Nat:
  match k:
    case 0n:
      1n
    case 1n+j:
      Nat.double(pw(j))

def nth(xs: List<&2, Nat>, i: Nat) -> Nat:
  hd0(List.drop(&2, Nat, xs, i))

def flat(t: Xd.Tree) -> List<&2, Nat>:
  match t:
    case Xd.TLeaf{v}:
      [v]
    case Xd.TNode{l, r}:
      List.append(&2, Nat, flat(l), flat(r))

def ip(t: Xd.Tree, +k: Nat) -> Bool:
  match t k:
    case Xd.TLeaf{_} 0n:
      True{}
    case Xd.TLeaf{_} 1n+_:
      False{}
    case Xd.TNode{_, _} 0n:
      False{}
    case Xd.TNode{+l, +r} 1n+j:
      Bool.and(ip(l, j), ip(r, j))

def HV(k: Nat, -h: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+j:
      {h == pw(j) : Nat}

def double_add(+p: Nat) -> {Nat.double(p) == Nat.add(p, p) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      Equal.trans(Nat, 2n+Nat.double(q), 2n+Nat.add(q, q), Nat.add(1n+q, 1n+q),
        Equal.cong(Nat, Nat, n => 2n+n, Nat.double(q), Nat.add(q, q), double_add(q)),
        Equal.cong(Nat, Nat, n => 1n+n, 1n+Nat.add(q, q), Nat.add(q, 1n+q), sy(Nat, Nat.add(q, 1n+q), 1n+Nat.add(q, q), add_succ(q, q))))

def dm2(+x: Nat, +d: Nat) -> {Nat.divmod.go(Nat.double(x), 1n, d, 0n) == (Nat.add(x, d), 0n) : Nat & Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat & Nat, Nat.divmod.go(Nat.double(p), 1n, 1n+d, 0n), (Nat.add(p, 1n+d), 0n), (1n+Nat.add(p, d), 0n),
        dm2(p, 1n+d),
        Equal.cong(Nat, Nat & Nat, n => (n, 0n), Nat.add(p, 1n+d), 1n+Nat.add(p, d), add_succ(p, d)))

def div2(+x: Nat) -> {Nat.div(Nat.double(x), 2n) == x : Nat}:
  Equal.trans(Nat, Nat.div(Nat.double(x), 2n), Nat.add(x, 0n), x,
    Equal.cong(Nat & Nat, Nat, p => Pair.fst(Nat, Nat, p), Nat.divmod.go(Nat.double(x), 1n, 0n, 0n), (Nat.add(x, 0n), 0n), dm2(x, 0n)),
    add_zero(x))

def lt_zero_false(a: Nat, e: {Nat.is_lt(a, 0n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match a:
    case 0n:
      e
    case 1n+_:
      e

def flat_len2(+x: Nat, +y: Nat, +p: Nat, e1: {x == p : Nat}, e2: {y == p : Nat}) -> {Nat.add(x, y) == Nat.double(p) : Nat}:
  %sy(Nat, Nat.double(p), Nat.add(p, p), double_add(p)) : {Nat.add(x, y) == _ : Nat}
  %e1 : {Nat.add(x, y) == Nat.add(_, p) : Nat}
  %e2 : {Nat.add(x, y) == Nat.add(x, _) : Nat}
  {==}

def nth_app_l(+xs: List<&2, Nat>, -ys: List<&2, Nat>, +i: Nat, h: {Nat.is_lt(i, List.length(&2, Nat, xs)) == True{} : Bool}) -> {nth(List.append(&2, Nat, xs, ys), i) == nth(xs, i) : Nat}:
  match xs i:
    case Nil{} _:
      ex_ft({nth(ys, i) == nth(Nil{}, i) : Nat}, lt_zero_false(i, h))
    case _ <> _ 0n:
      {==}
    case _ <> +t 1n+p:
      nth_app_l(t, ys, p, h)

def nth_app_r(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +i: Nat, h: {Nat.is_lt(i, List.length(&2, Nat, xs)) == False{} : Bool}) -> {nth(List.append(&2, Nat, xs, ys), i) == nth(ys, Nat.sub(i, List.length(&2, Nat, xs))) : Nat}:
  match xs i:
    case Nil{} _:
      Equal.cong(Nat, Nat, n => nth(ys, n), i, Nat.sub(i, 0n), sy(Nat, Nat.sub(i, 0n), i, sub_zero(i)))
    case _ <> _ 0n:
      ex_tf({nth(List.append(&2, Nat, xs, ys), 0n) == nth(ys, Nat.sub(0n, List.length(&2, Nat, xs))) : Nat}, h)
    case _ <> +t 1n+p:
      nth_app_r(t, ys, p, h)

def sub_lt_add(+i: Nat, +p: Nat, +q: Nat, z: {Nat.is_lt(i, p) == False{} : Bool}, lt: {Nat.is_lt(i, Nat.add(p, q)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(i, p), q) == True{} : Bool}:
  match i p:
    case _ 0n:
      %sub_zero(i) : {Nat.is_lt(_, q) == True{} : Bool}
      lt
    case 0n 1n+b:
      ex_tf({Nat.is_lt(Nat.sub(0n, 1n+b), q) == True{} : Bool}, z)
    case 1n+a 1n+b:
      sub_lt_add(a, b, q, z, lt)

def flat_len(t: Xd.Tree, +k: Nat, +pt: {ip(t, k) == True{} : Bool}) -> {List.length(&2, Nat, flat(t)) == pw(k) : Nat}:
  match t k:
    case Xd.TLeaf{_} 0n:
      {==}
    case Xd.TLeaf{_} 1n+_:
      ex_ft({List.length(&2, Nat, flat(t)) == pw(k) : Nat}, pt)
    case Xd.TNode{_, _} 0n:
      ex_ft({List.length(&2, Nat, flat(t)) == pw(k) : Nat}, pt)
    case Xd.TNode{+l, +r} 1n+j:
      Equal.trans(Nat, List.length(&2, Nat, List.append(&2, Nat, flat(l), flat(r))), Nat.add(List.length(&2, Nat, flat(l)), List.length(&2, Nat, flat(r))), Nat.double(pw(j)),
        len_app(flat(l), flat(r)),
        flat_len2(List.length(&2, Nat, flat(l)), List.length(&2, Nat, flat(r)), pw(j), flat_len(l, j, and_l(ip(l, j), ip(r, j), pt)), flat_len(r, j, and_r(ip(l, j), ip(r, j), pt))))

def leaf_i(+i: Nat, +v: Nat, lt: {Nat.is_lt(i, 1n) == True{} : Bool}) -> {v == nth([v], i) : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      ex_ft({v == nth([v], 1n+p) : Nat}, lt_zero_false(p, lt))

def hv_child(+j: Nat, +h: Nat, e: {h == pw(j) : Nat}) -> HV(j, Nat.div(h, 2n)):
  match j:
    case 0n:
      Unit{}
    case 1n+m:
      %sy(Nat, h, pw(1n+m), e) : {Nat.div(_, 2n) == pw(m) : Nat}
      div2(pw(m))


def nc_cast(+i: Nat, +h: Nat, +p: Nat, hh: {h == p : Nat}, e: {Nat.is_lt(i, h) == True{} : Bool}) -> {Nat.is_lt(i, p) == True{} : Bool}:
  %hh : {Nat.is_lt(i, _) == True{} : Bool}
  e

def nc_cast2(+i: Nat, +p: Nat, +n: Nat, ln: {n == p : Nat}, e: {Nat.is_lt(i, p) == True{} : Bool}) -> {Nat.is_lt(i, n) == True{} : Bool}:
  %sy(Nat, n, p, ln) : {Nat.is_lt(i, _) == True{} : Bool}
  e

def nc_f(+i: Nat, +h: Nat, +n: Nat, en: {n == h : Nat}, e: {Nat.is_lt(i, h) == False{} : Bool}) -> {Nat.is_lt(i, n) == False{} : Bool}:
  %sy(Nat, n, h, en) : {Nat.is_lt(i, _) == False{} : Bool}
  e

def nr_lt(+i: Nat, +h: Nat, +p: Nat, hh: {h == p : Nat}, lt: {Nat.is_lt(i, Nat.double(p)) == True{} : Bool}) -> {Nat.is_lt(i, Nat.add(h, p)) == True{} : Bool}:
  %sy(Nat, h, p, hh) : {Nat.is_lt(i, Nat.add(_, p)) == True{} : Bool}
  %double_add(p) : {Nat.is_lt(i, _) == True{} : Bool}
  lt

def node_r(+l: Xd.Tree, +r: Xd.Tree, +h: Nat, +i: Nat, +p: Nat, +ez: {Nat.is_lt(i, h) == False{} : Bool}, +hh: {h == p : Nat},
  lt: {Nat.is_lt(i, Nat.double(p)) == True{} : Bool}, +lenl: {List.length(&2, Nat, flat(l)) == p : Nat},
  ihR: {Nat.is_lt(Nat.sub(i, h), p) == True{} : Bool} -> {Xd.tree_get.go(r, Nat.div(h, 2n), Nat.sub(i, h), Nat.is_lt(Nat.sub(i, h), Nat.div(h, 2n))) == nth(flat(r), Nat.sub(i, h)) : Nat}) ->
  {Xd.tree_get.go(Xd.TNode{l, r}, h, i, False{}) == nth(List.append(&2, Nat, flat(l), flat(r)), i) : Nat}:
  +eHL = {Equal.trans(Nat, List.length(&2, Nat, flat(l)), p, h, lenl, sy(Nat, h, p, hh)) : {List.length(&2, Nat, flat(l)) == h : Nat}}
  +lt2 = {nr_lt(i, h, p, hh, lt) : {Nat.is_lt(i, Nat.add(h, p)) == True{} : Bool}}
  +zr = {nc_f(i, h, List.length(&2, Nat, flat(l)), eHL, ez) : {Nat.is_lt(i, List.length(&2, Nat, flat(l))) == False{} : Bool}}
  Equal.trans(Nat, Xd.tree_get.go(r, Nat.div(h, 2n), Nat.sub(i, h), Nat.is_lt(Nat.sub(i, h), Nat.div(h, 2n))), nth(flat(r), Nat.sub(i, h)), nth(List.append(&2, Nat, flat(l), flat(r)), i),
    ihR(sub_lt_add(i, h, p, ez, lt2)),
    Equal.trans(Nat, nth(flat(r), Nat.sub(i, h)), nth(flat(r), Nat.sub(i, List.length(&2, Nat, flat(l)))), nth(List.append(&2, Nat, flat(l), flat(r)), i),
      Equal.cong(Nat, Nat, n => nth(flat(r), Nat.sub(i, n)), h, List.length(&2, Nat, flat(l)), sy(Nat, List.length(&2, Nat, flat(l)), h, eHL)),
      sy(Nat, nth(List.append(&2, Nat, flat(l), flat(r)), i), nth(flat(r), Nat.sub(i, List.length(&2, Nat, flat(l)))), nth_app_r(flat(l), flat(r), i, zr))))

def node_c(z: Bool, +l: Xd.Tree, +r: Xd.Tree, +h: Nat, +i: Nat, +p: Nat, ez: {Nat.is_lt(i, h) == z : Bool}, +hh: {h == p : Nat},
  lt: {Nat.is_lt(i, Nat.double(p)) == True{} : Bool}, +lenl: {List.length(&2, Nat, flat(l)) == p : Nat},
  ihL: {Nat.is_lt(i, p) == True{} : Bool} -> {Xd.tree_get.go(l, Nat.div(h, 2n), i, Nat.is_lt(i, Nat.div(h, 2n))) == nth(flat(l), i) : Nat},
  ihR: {Nat.is_lt(Nat.sub(i, h), p) == True{} : Bool} -> {Xd.tree_get.go(r, Nat.div(h, 2n), Nat.sub(i, h), Nat.is_lt(Nat.sub(i, h), Nat.div(h, 2n))) == nth(flat(r), Nat.sub(i, h)) : Nat}) ->
  {Xd.tree_get.go(Xd.TNode{l, r}, h, i, z) == nth(List.append(&2, Nat, flat(l), flat(r)), i) : Nat}:
  match z:
    case True{}:
      +x = {nc_cast(i, h, p, hh, ez) : {Nat.is_lt(i, p) == True{} : Bool}}
      Equal.trans(Nat, Xd.tree_get.go(l, Nat.div(h, 2n), i, Nat.is_lt(i, Nat.div(h, 2n))), nth(flat(l), i), nth(List.append(&2, Nat, flat(l), flat(r)), i),
        ihL(x),
        sy(Nat, nth(List.append(&2, Nat, flat(l), flat(r)), i), nth(flat(l), i), nth_app_l(flat(l), flat(r), i, nc_cast2(i, p, List.length(&2, Nat, flat(l)), lenl, x))))
    case False{}:
      node_r(l, r, h, i, p, ez, hh, lt, lenl, ihR)

def get_ok(+k: Nat, t: Xd.Tree, +h: Nat, +i: Nat, +pt: {ip(t, k) == True{} : Bool}, +hh: HV(k, h), +lt: {Nat.is_lt(i, pw(k)) == True{} : Bool}) ->
  {Xd.tree_get.go(t, h, i, Nat.is_lt(i, h)) == nth(flat(t), i) : Nat}:
  match k t:
    case 0n Xd.TLeaf{+v}:
      leaf_i(i, v, lt)
    case 0n Xd.TNode{_, _}:
      ex_ft({Xd.tree_get.go(t, h, i, Nat.is_lt(i, h)) == nth(flat(t), i) : Nat}, pt)
    case 1n+_ Xd.TLeaf{_}:
      ex_ft({Xd.tree_get.go(t, h, i, Nat.is_lt(i, h)) == nth(flat(t), i) : Nat}, pt)
    case 1n+j Xd.TNode{+l, +r}:
      node_c(Nat.is_lt(i, h), l, r, h, i, pw(j), {==}, hh, lt, flat_len(l, j, and_l(ip(l, j), ip(r, j), pt)),
        x => get_ok(j, l, Nat.div(h, 2n), i, and_l(ip(l, j), ip(r, j), pt), hv_child(j, h, hh), x),
        x => get_ok(j, r, Nat.div(h, 2n), Nat.sub(i, h), and_r(ip(l, j), ip(r, j), pt), hv_child(j, h, hh), x))

def P2(xs: List<&2, Xd.Tree>) -> List<&2, Xd.Tree>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> Nil{}:
      [Xd.TNode{x, Xd.TLeaf{0n}}]
    case x <> y <> t:
      Xd.TNode{x, y} <> P2(t)

def pairs_eq(+xs: List<&2, Xd.Tree>, +acc: List<&2, Xd.Tree>) -> {Xd.pairs(xs, acc) == List.reverse.go(&2, Xd.Tree, acc, P2(xs)) : List<&2, Xd.Tree>}:
  match xs:
    case Nil{}:
      {==}
    case _ <> Nil{}:
      {==}
    case +x <> +y <> +t:
      pairs_eq(t, Xd.TNode{x, y} <> acc)

def TL(xs: List<&2, Nat>) -> List<&2, Xd.Tree>:
  match xs:
    case Nil{}:
      Nil{}
    case v <> t:
      Xd.TLeaf{v} <> TL(t)

def to_eq(+xs: List<&2, Nat>, +acc: List<&2, Xd.Tree>) -> {Xd.to_leaves(xs, acc) == List.reverse.go(&2, Xd.Tree, acc, TL(xs)) : List<&2, Xd.Tree>}:
  match xs:
    case Nil{}:
      {==}
    case +v <> +t:
      to_eq(t, Xd.TLeaf{v} <> acc)

def Cat(ts: List<&2, Xd.Tree>) -> List<&2, Nat>:
  match ts:
    case Nil{}:
      Nil{}
    case t <> r:
      List.append(&2, Nat, flat(t), Cat(r))

def allp(ts: List<&2, Xd.Tree>, +k: Nat) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case t <> r:
      Bool.and(ip(t, k), allp(r, k))

def tl_len(+ys: List<&2, Nat>) -> {List.length(&2, Xd.Tree, TL(ys)) == List.length(&2, Nat, ys) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case _ <> +t:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Xd.Tree, TL(t)), List.length(&2, Nat, t), tl_len(t))

def tl_all(ys: List<&2, Nat>) -> {allp(TL(ys), 0n) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case _ <> t:
      tl_all(t)

def tl_cat(+ys: List<&2, Nat>) -> {Cat(TL(ys)) == ys : List<&2, Nat>}:
  match ys:
    case Nil{}:
      {==}
    case +v <> +t:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => v <> z, Cat(TL(t)), t, tl_cat(t))

def P2_step(+x: Xd.Tree, +y: Xd.Tree, +t: List<&2, Xd.Tree>, +k: Nat, +q: Nat, +px: {ip(x, k) == True{} : Bool}, +py: {ip(y, k) == True{} : Bool},
  ih: {List.length(&2, Xd.Tree, P2(t)) == q : Nat} & ({allp(P2(t), 1n+k) == True{} : Bool} & {Cat(P2(t)) == Cat(t) : List<&2, Nat>})) ->
  {List.length(&2, Xd.Tree, P2(x <> y <> t)) == 1n+q : Nat} & ({allp(P2(x <> y <> t), 1n+k) == True{} : Bool} & {Cat(P2(x <> y <> t)) == Cat(x <> y <> t) : List<&2, Nat>}):
  match ih:
    case (e1, (e2, e3)):
      (Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Xd.Tree, P2(t)), q, e1),
        (and_mk(Bool.and(ip(x, k), ip(y, k)), allp(P2(t), 1n+k), and_mk(ip(x, k), ip(y, k), px, py), e2),
          Equal.trans(List<&2, Nat>, List.append(&2, Nat, List.append(&2, Nat, flat(x), flat(y)), Cat(P2(t))), List.append(&2, Nat, flat(x), List.append(&2, Nat, flat(y), Cat(P2(t)))), List.append(&2, Nat, flat(x), List.append(&2, Nat, flat(y), Cat(t))),
            app_assocN(flat(x), flat(y), Cat(P2(t))),
            Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, flat(x), List.append(&2, Nat, flat(y), z)), Cat(P2(t)), Cat(t), e3))))

def P2_props(+m: Nat, +xs: List<&2, Xd.Tree>, +k: Nat, +h: {List.length(&2, Xd.Tree, xs) == Nat.double(m) : Nat}, +apt: {allp(xs, k) == True{} : Bool}) ->
  {List.length(&2, Xd.Tree, P2(xs)) == m : Nat} & ({allp(P2(xs), 1n+k) == True{} : Bool} & {Cat(P2(xs)) == Cat(xs) : List<&2, Nat>}):
  match m xs:
    case 0n Nil{}:
      ({==}, ({==}, {==}))
    case 0n _ <> r:
      absurd({List.length(&2, Xd.Tree, P2(xs)) == 0n : Nat} & ({allp(P2(xs), 1n+k) == True{} : Bool} & {Cat(P2(xs)) == Cat(xs) : List<&2, Nat>}), nz_empty(List.length(&2, Xd.Tree, r), h))
    case 1n+q Nil{}:
      absurd({List.length(&2, Xd.Tree, P2(Nil{})) == 1n+q : Nat} & ({allp(P2(Nil{}), 1n+k) == True{} : Bool} & {Cat(P2(Nil{})) == Cat(Nil{}) : List<&2, Nat>}), zn_empty(1n+Nat.double(q), h))
    case 1n+q _ <> Nil{}:
      absurd({List.length(&2, Xd.Tree, P2(xs)) == 1n+q : Nat} & ({allp(P2(xs), 1n+k) == True{} : Bool} & {Cat(P2(xs)) == Cat(xs) : List<&2, Nat>}), zn_empty(Nat.double(q), succ_inj(0n, 1n+Nat.double(q), h)))
    case 1n+q +x <> +y <> +t:
      P2_step(x, y, t, k, q, and_l(ip(x, k), Bool.and(ip(y, k), allp(t, k)), apt), and_l(ip(y, k), allp(t, k), and_r(ip(x, k), Bool.and(ip(y, k), allp(t, k)), apt)),
        P2_props(q, t, k, succ_inj(List.length(&2, Xd.Tree, t), Nat.double(q), succ_inj(1n+List.length(&2, Xd.Tree, t), 1n+Nat.double(q), h)), and_r(ip(y, k), allp(t, k), and_r(ip(x, k), Bool.and(ip(y, k), allp(t, k)), apt))))

def tr_ip(+p: Nat, +k: Nat, +T: Xd.Tree, r: {ip(T, Nat.add(p, 1n+k)) == True{} : Bool}) -> {ip(T, 1n+Nat.add(p, k)) == True{} : Bool}:
  %add_succ(p, k) : {ip(T, _) == True{} : Bool}
  r

def tr_step2(+p: Nat, +k: Nat, +T: Xd.Tree, -xs: List<&2, Xd.Tree>, -ps: List<&2, Xd.Tree>, e3: {Cat(ps) == Cat(xs) : List<&2, Nat>}, res: {ip(T, Nat.add(p, 1n+k)) == True{} : Bool} & {flat(T) == Cat(ps) : List<&2, Nat>}) ->
  {ip(T, 1n+Nat.add(p, k)) == True{} : Bool} & {flat(T) == Cat(xs) : List<&2, Nat>}:
  match res:
    case (r1, r2):
      (tr_ip(p, k, T, r1), Equal.trans(List<&2, Nat>, flat(T), Cat(ps), Cat(xs), r2, e3))

def tr_step(+p: Nat, +k: Nat, -xs: List<&2, Xd.Tree>, +ps: List<&2, Xd.Tree>,
  props: {List.length(&2, Xd.Tree, ps) == pw(p) : Nat} & ({allp(ps, 1n+k) == True{} : Bool} & {Cat(ps) == Cat(xs) : List<&2, Nat>}),
  ih: {List.length(&2, Xd.Tree, ps) == pw(p) : Nat} -> {allp(ps, 1n+k) == True{} : Bool} -> ({ip(Xd.tree_rounds(p, ps), Nat.add(p, 1n+k)) == True{} : Bool} & {flat(Xd.tree_rounds(p, ps)) == Cat(ps) : List<&2, Nat>})) ->
  {ip(Xd.tree_rounds(p, ps), 1n+Nat.add(p, k)) == True{} : Bool} & {flat(Xd.tree_rounds(p, ps)) == Cat(xs) : List<&2, Nat>}:
  match props:
    case (e1, (e2, e3)):
      tr_step2(p, k, Xd.tree_rounds(p, ps), xs, ps, e3, ih(e1, e2))

def tr_ok(+d: Nat, +xs: List<&2, Xd.Tree>, +k: Nat, +h: {List.length(&2, Xd.Tree, xs) == pw(d) : Nat}, +apt: {allp(xs, k) == True{} : Bool}) ->
  {ip(Xd.tree_rounds(d, xs), Nat.add(d, k)) == True{} : Bool} & {flat(Xd.tree_rounds(d, xs)) == Cat(xs) : List<&2, Nat>}:
  match d:
    case 0n:
      match xs:
        case Nil{}:
          absurd({ip(Xd.tree_rounds(0n, Nil{}), Nat.add(0n, k)) == True{} : Bool} & {flat(Xd.tree_rounds(0n, Nil{})) == Cat(Nil{}) : List<&2, Nat>}, zn_empty(0n, h))
        case +x <> Nil{}:
          (and_l(ip(x, k), True{}, apt), sy(List<&2, Nat>, List.append(&2, Nat, flat(x), Nil{}), flat(x), app_nil(&2, Nat, flat(x))))
        case +x <> +y <> +t:
          absurd({ip(Xd.tree_rounds(0n, x <> y <> t), Nat.add(0n, k)) == True{} : Bool} & {flat(Xd.tree_rounds(0n, x <> y <> t)) == Cat(x <> y <> t) : List<&2, Nat>}, nz_empty(List.length(&2, Xd.Tree, t), succ_inj(1n+List.length(&2, Xd.Tree, t), 0n, h)))
    case 1n+p:
      %sy(List<&2, Xd.Tree>, Xd.pairs(xs, Nil{}), P2(xs), pairs_eq(xs, Nil{})) : {ip(Xd.tree_rounds(p, _), 1n+Nat.add(p, k)) == True{} : Bool} & {flat(Xd.tree_rounds(p, _)) == Cat(xs) : List<&2, Nat>}
      tr_step(p, k, xs, P2(xs), P2_props(pw(p), xs, k, h, apt),
        e1 => e2 => tr_ok(p, P2(xs), 1n+k, e1, e2))

def mul2(+x: Nat) -> {Nat.mul(x, 2n) == Nat.double(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 2n+n, Nat.mul(p, 2n), Nat.double(p), mul2(p))

def dbl_pos(x: Nat, h: {Nat.is_le(1n, x) == True{} : Bool}) -> {Nat.is_le(1n, Nat.double(x)) == True{} : Bool}:
  match x:
    case 0n:
      ex_ft({Nat.is_le(1n, 0n) == True{} : Bool}, h)
    case 1n+q:
      le_zero(1n+Nat.double(q))

def pw_pos(+d: Nat) -> {Nat.is_le(1n, pw(d)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+j:
      dbl_pos(pw(j), pw_pos(j))

def len_pad(+p: Nat, +acc: List<&2, Nat>) -> {List.length(&2, Nat, Xd.pad(p, acc)) == Nat.add(p, List.length(&2, Nat, acc)) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      Equal.trans(Nat, List.length(&2, Nat, Xd.pad(q, 0n <> acc)), Nat.add(q, 1n+List.length(&2, Nat, acc)), 1n+Nat.add(q, List.length(&2, Nat, acc)), len_pad(q, 0n <> acc), add_succ(q, List.length(&2, Nat, acc)))

def ge_le(a: Nat, b: Nat, h: {Nat.is_ge(a, b) == True{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      ex_ft({Nat.is_le(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      le_zero(1n+p)
    case 1n+p 1n+q:
      ge_le(p, q, h)

def le_add_l(+c: Nat, +Y: Nat) -> {Nat.is_le(Y, Nat.add(c, Y)) == True{} : Bool}:
  match c:
    case 0n:
      le_refl(Y)
    case 1n+q:
      le_step(Y, Nat.add(q, Y), le_add_l(q, Y))

def ge1_add(+c: Nat, +Y: Nat, h: {Nat.is_le(1n, c) == True{} : Bool}) -> {Nat.is_le(1n+Y, Nat.add(c, Y)) == True{} : Bool}:
  match c:
    case 0n:
      ex_ft({Nat.is_le(1n+Y, Nat.add(0n, Y)) == True{} : Bool}, h)
    case 1n+q:
      le_add_l(q, Y)

def fuel_step(+n: Nat, +cap: Nat, +p: Nat, +c2: Nat, ec2: {c2 == Nat.add(cap, cap) : Nat}, pos: {Nat.is_le(1n, cap) == True{} : Bool}, h: {Nat.is_le(n, Nat.add(cap, 1n+p)) == True{} : Bool}) ->
  {Nat.is_le(n, Nat.add(c2, p)) == True{} : Bool}:
  +Y = Nat.add(cap, p)
  +h1 = {cast_right(n, 1n+Y, Nat.add(cap, 1n+p), add_succ(cap, p), h) : {Nat.is_le(n, 1n+Y) == True{} : Bool}}
  cast_right(n, Nat.add(c2, p), Nat.add(cap, Y),
    Equal.trans(Nat, Nat.add(cap, Y), Nat.add(Nat.add(cap, cap), p), Nat.add(c2, p),
      sy(Nat, Nat.add(Nat.add(cap, cap), p), Nat.add(cap, Y), add_assoc(cap, cap, p)),
      Equal.cong(Nat, Nat, z => Nat.add(z, p), Nat.add(cap, cap), c2, sy(Nat, c2, Nat.add(cap, cap), ec2))),
    le_trans(n, 1n+Y, Nat.add(cap, Y), h1, ge1_add(cap, Y, pos)))

def cast_pos(+cap: Nat, +d: Nat, e: {cap == pw(d) : Nat}) -> {Nat.is_le(1n, cap) == True{} : Bool}:
  cast_right(1n, cap, pw(d), sy(Nat, cap, pw(d), e), pw_pos(d))

def DepthOK(dg: Nat & Nat, +n: Nat) -> Type:
  match dg:
    case (+d, +c):
      {c == pw(d) : Nat} & {Nat.is_le(n, c) == True{} : Bool}

def depth_ok(+f: Nat, +n: Nat, +cap: Nat, +d: Nat, +z: Bool, +e: {cap == pw(d) : Nat}, +fuel: {Nat.is_le(n, Nat.add(cap, f)) == True{} : Bool}, +ez: {Nat.is_ge(cap, n) == z : Bool}) ->
  DepthOK(Xd.depth_of.go(f, n, cap, d, z), n):
  match f z:
    case 0n True{}:
      (e, ge_le(cap, n, ez))
    case 0n False{}:
      (e, cast_right(n, cap, Nat.add(cap, 0n), add_zero(cap), fuel))
    case 1n+p True{}:
      (e, ge_le(cap, n, ez))
    case 1n+p False{}:
      depth_ok(p, n, Nat.mul(cap, 2n), Nat.add(d, 1n), Nat.is_ge(Nat.mul(cap, 2n), n),
        Equal.trans(Nat, Nat.mul(cap, 2n), Nat.double(cap), pw(Nat.add(d, 1n)), mul2(cap),
          Equal.trans(Nat, Nat.double(cap), pw(1n+d), pw(Nat.add(d, 1n)),
            Equal.cong(Nat, Nat, x => Nat.double(x), cap, pw(d), e),
            Equal.cong(Nat, Nat, x => pw(x), 1n+d, Nat.add(d, 1n), sy(Nat, Nat.add(d, 1n), 1n+d, add1(d))))),
        fuel_step(n, cap, p, Nat.mul(cap, 2n),
          Equal.trans(Nat, Nat.mul(cap, 2n), Nat.double(cap), Nat.add(cap, cap), mul2(cap), double_add(cap)),
          cast_pos(cap, d, e), fuel),
        {==})

type TW is Data:
  TW{a: Bool, b: List<&2, Nat>}

def twa(x: TW) -> Bool:
  match x:
    case TW{a, _}:
      a

def twb(x: TW) -> List<&2, Nat>:
  match x:
    case TW{_, b}:
      b

def ht(t: Xd.Tree) -> Nat:
  match t:
    case Xd.TLeaf{_}:
      0n
    case Xd.TNode{l, _}:
      1n+ht(l)

def ip_ht(t: Xd.Tree, +k: Nat, +h: {ip(t, k) == True{} : Bool}) -> {ht(t) == k : Nat}:
  match t k:
    case Xd.TLeaf{_} 0n:
      {==}
    case Xd.TLeaf{_} 1n+_:
      ex_ft({ht(t) == k : Nat}, h)
    case Xd.TNode{_, _} 0n:
      ex_ft({ht(t) == k : Nat}, h)
    case Xd.TNode{+l, +r} 1n+j:
      Equal.cong(Nat, Nat, n => 1n+n, ht(l), j, ip_ht(l, j, and_l(ip(l, j), ip(r, j), h)))

def hvb(k: Nat, +h: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+j:
      Nat.is_eq(h, pw(j))

def hv_of(+k: Nat, +h: Nat, e: {hvb(k, h) == True{} : Bool}) -> HV(k, h):
  match k:
    case 0n:
      Unit{}
    case 1n+j:
      nat_eq(h, pw(j), e)

def hvb_of(+k: Nat, +h: Nat, e: HV(k, h)) -> {hvb(k, h) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      is_eq_e(h, pw(j), e)

def wb(+t: Xd.Tree, +h: Nat, +A: List<&2, Nat>, +n: Nat) -> Bool:
  Bool.and(Bool.and(ip(t, ht(t)), hvb(ht(t), h)), Bool.and(Nat.is_eq(List.length(&2, Nat, A), n), Nat.is_le(n, pw(ht(t)))))

def W(+t: Xd.Tree, +h: Nat, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>) -> Data:
  {TW{wb(t, h, A, n), flat(t)} == TW{True{}, List.append(&2, Nat, A, P)} : TW}

def lt_le_lt(+i: Nat, +n: Nat, +c: Nat, lt: {Nat.is_lt(i, n) == True{} : Bool}, le: {Nat.is_le(n, c) == True{} : Bool}) -> {Nat.is_lt(i, c) == True{} : Bool}:
  lt_of_le(i, c, le_trans(1n+i, n, c, le_of_lt(i, n, lt), le))

def lookup(+t: Xd.Tree, +h: Nat, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +w: W(t, h, A, n, P), +i: Nat, +lt: {Nat.is_lt(i, n) == True{} : Bool}) ->
  {Xd.tree_get(t, h, i) == nth(A, i) : Nat}:
  +b = {Equal.cong(TW, Bool, x => twa(x), TW{wb(t, h, A, n), flat(t)}, TW{True{}, List.append(&2, Nat, A, P)}, w) : {wb(t, h, A, n) == True{} : Bool}}
  +ef = {Equal.cong(TW, List<&2, Nat>, x => twb(x), TW{wb(t, h, A, n), flat(t)}, TW{True{}, List.append(&2, Nat, A, P)}, w) : {flat(t) == List.append(&2, Nat, A, P) : List<&2, Nat>}}
  +b1 = {and_l(Bool.and(ip(t, ht(t)), hvb(ht(t), h)), Bool.and(Nat.is_eq(List.length(&2, Nat, A), n), Nat.is_le(n, pw(ht(t)))), b) : {Bool.and(ip(t, ht(t)), hvb(ht(t), h)) == True{} : Bool}}
  +b2 = {and_r(Bool.and(ip(t, ht(t)), hvb(ht(t), h)), Bool.and(Nat.is_eq(List.length(&2, Nat, A), n), Nat.is_le(n, pw(ht(t)))), b) : {Bool.and(Nat.is_eq(List.length(&2, Nat, A), n), Nat.is_le(n, pw(ht(t)))) == True{} : Bool}}
  +ln = {nat_eq(List.length(&2, Nat, A), n, and_l(Nat.is_eq(List.length(&2, Nat, A), n), Nat.is_le(n, pw(ht(t))), b2)) : {List.length(&2, Nat, A) == n : Nat}}
  Equal.trans(Nat, Xd.tree_get.go(t, h, i, Nat.is_lt(i, h)), nth(flat(t), i), nth(A, i),
    get_ok(ht(t), t, h, i, and_l(ip(t, ht(t)), hvb(ht(t), h), b1), hv_of(ht(t), h, and_r(ip(t, ht(t)), hvb(ht(t), h), b1)), lt_le_lt(i, n, pw(ht(t)), lt, and_r(Nat.is_eq(List.length(&2, Nat, A), n), Nat.is_le(n, pw(ht(t))), b2))),
    Equal.trans(Nat, nth(flat(t), i), nth(List.append(&2, Nat, A, P), i), nth(A, i),
      Equal.cong(List<&2, Nat>, Nat, z => nth(z, i), flat(t), List.append(&2, Nat, A, P), ef),
      nth_app_l(A, P, i, nc_cast2(i, n, List.length(&2, Nat, A), ln, lt))))

def tw_mk(-a: Bool, -b: List<&2, Nat>, -c: List<&2, Nat>, x: {a == True{} : Bool}, y: {b == c : List<&2, Nat>}) -> {TW{a, b} == TW{True{}, c} : TW}:
  %x : {TW{a, b} == TW{_, c} : TW}
  %y : {TW{a, b} == TW{a, _} : TW}
  {==}

def add_sub(n: Nat, +c: Nat, h: {Nat.is_le(n, c) == True{} : Bool}) -> {Nat.add(n, Nat.sub(c, n)) == c : Nat}:
  match n c:
    case 0n _:
      sub_zero(c)
    case 1n+p 0n:
      ex_ft({Nat.add(1n+p, Nat.sub(0n, 1n+p)) == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, Nat.sub(q, p)), q, add_sub(p, q, h))

def ys_len(+xs: List<&2, Nat>, +n: Nat, +cap: Nat, hn: {List.length(&2, Nat, xs) == n : Nat}, le: {Nat.is_le(n, cap) == True{} : Bool}) ->
  {List.length(&2, Nat, List.append(&2, Nat, xs, Xd.pad(Nat.sub(cap, n), Nil{}))) == cap : Nat}:
  %sy(Nat, List.length(&2, Nat, List.append(&2, Nat, xs, Xd.pad(Nat.sub(cap, n), Nil{}))), Nat.add(List.length(&2, Nat, xs), List.length(&2, Nat, Xd.pad(Nat.sub(cap, n), Nil{}))), len_app(xs, Xd.pad(Nat.sub(cap, n), Nil{}))) : {_ == cap : Nat}
  %sy(Nat, List.length(&2, Nat, Xd.pad(Nat.sub(cap, n), Nil{})), Nat.add(Nat.sub(cap, n), 0n), len_pad(Nat.sub(cap, n), Nil{})) : {Nat.add(List.length(&2, Nat, xs), _) == cap : Nat}
  %sy(Nat, Nat.add(Nat.sub(cap, n), 0n), Nat.sub(cap, n), add_zero(Nat.sub(cap, n))) : {Nat.add(List.length(&2, Nat, xs), _) == cap : Nat}
  %sy(Nat, List.length(&2, Nat, xs), n, hn) : {Nat.add(_, Nat.sub(cap, n)) == cap : Nat}
  add_sub(n, cap, le)

def to_nil(+ys: List<&2, Nat>) -> {Xd.to_leaves(ys, Nil{}) == TL(ys) : List<&2, Xd.Tree>}:
  to_eq(ys, Nil{})

def lf_len(+ys: List<&2, Nat>) -> {List.length(&2, Xd.Tree, Xd.to_leaves(ys, Nil{})) == List.length(&2, Nat, ys) : Nat}:
  %sy(List<&2, Xd.Tree>, Xd.to_leaves(ys, Nil{}), TL(ys), to_nil(ys)) : {List.length(&2, Xd.Tree, _) == List.length(&2, Nat, ys) : Nat}
  tl_len(ys)

def lf_all(+ys: List<&2, Nat>) -> {allp(Xd.to_leaves(ys, Nil{}), 0n) == True{} : Bool}:
  %sy(List<&2, Xd.Tree>, Xd.to_leaves(ys, Nil{}), TL(ys), to_nil(ys)) : {allp(_, 0n) == True{} : Bool}
  tl_all(ys)

def lf_cat(+ys: List<&2, Nat>) -> {Cat(Xd.to_leaves(ys, Nil{})) == ys : List<&2, Nat>}:
  %sy(List<&2, Xd.Tree>, Xd.to_leaves(ys, Nil{}), TL(ys), to_nil(ys)) : {Cat(_) == ys : List<&2, Nat>}
  tl_cat(ys)

def TabW(tab: Xd.Tab, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>) -> Data:
  match tab:
    case Xd.Tab{+t, +h}:
      W(t, h, A, n, P)

def add_z(+d: Nat, +T: Xd.Tree, e: {ip(T, Nat.add(d, 0n)) == True{} : Bool}) -> {ip(T, d) == True{} : Bool}:
  %sy(Nat, d, Nat.add(d, 0n), sy(Nat, Nat.add(d, 0n), d, add_zero(d))) : {ip(T, _) == True{} : Bool}
  e

def tab_b(+T: Xd.Tree, +d: Nat, +cap: Nat, +xs: List<&2, Nat>, +n: Nat, +pt: {ip(T, d) == True{} : Bool}, +eh: {ht(T) == d : Nat},
  +e1: {cap == pw(d) : Nat}, +e2: {Nat.is_le(n, cap) == True{} : Bool}, +hn: {List.length(&2, Nat, xs) == n : Nat}) ->
  {wb(T, Nat.div(cap, 2n), xs, n) == True{} : Bool}:
  %sy(Nat, ht(T), d, eh) : {Bool.and(Bool.and(ip(T, _), hvb(_, Nat.div(cap, 2n))), Bool.and(Nat.is_eq(List.length(&2, Nat, xs), n), Nat.is_le(n, pw(_)))) == True{} : Bool}
  and_mk(Bool.and(ip(T, d), hvb(d, Nat.div(cap, 2n))), Bool.and(Nat.is_eq(List.length(&2, Nat, xs), n), Nat.is_le(n, pw(d))),
    and_mk(ip(T, d), hvb(d, Nat.div(cap, 2n)), pt, hvb_of(d, Nat.div(cap, 2n), hv_child(d, cap, e1))),
    and_mk(Nat.is_eq(List.length(&2, Nat, xs), n), Nat.is_le(n, pw(d)), is_eq_e(List.length(&2, Nat, xs), n, hn), cast_right(n, pw(d), cap, e1, e2)))

def tab_w(+T: Xd.Tree, +d: Nat, +cap: Nat, +xs: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +pt: {ip(T, d) == True{} : Bool}, +ef: {flat(T) == List.append(&2, Nat, xs, P) : List<&2, Nat>},
  +e1: {cap == pw(d) : Nat}, +e2: {Nat.is_le(n, cap) == True{} : Bool}, +hn: {List.length(&2, Nat, xs) == n : Nat}) ->
  W(T, Nat.div(cap, 2n), xs, n, P):
  +eh = {ip_ht(T, d, pt) : {ht(T) == d : Nat}}
  tw_mk(wb(T, Nat.div(cap, 2n), xs, n), flat(T), List.append(&2, Nat, xs, P), tab_b(T, d, cap, xs, n, pt, eh, e1, e2, hn), ef)

def tab_r(+xs: List<&2, Nat>, +n: Nat, +d: Nat, +cap: Nat, +ys: List<&2, Nat>, +L: List<&2, Xd.Tree>, -P: List<&2, Nat>, +hn: {List.length(&2, Nat, xs) == n : Nat}, +e1: {cap == pw(d) : Nat}, +e2: {Nat.is_le(n, cap) == True{} : Bool},
  +cat: {Cat(L) == List.append(&2, Nat, xs, P) : List<&2, Nat>},
  res: {ip(Xd.tree_rounds(d, L), Nat.add(d, 0n)) == True{} : Bool} & {flat(Xd.tree_rounds(d, L)) == Cat(L) : List<&2, Nat>}) ->
  W(Xd.tree_rounds(d, L), Nat.div(cap, 2n), xs, n, P):
  match res:
    case (pt, fl):
      tab_w(Xd.tree_rounds(d, L), d, cap, xs, n, P, add_z(d, Xd.tree_rounds(d, L), pt), Equal.trans(List<&2, Nat>, flat(Xd.tree_rounds(d, L)), Cat(L), List.append(&2, Nat, xs, P), fl, cat), e1, e2, hn)

def tabm_go(+xs: List<&2, Nat>, +n: Nat, +d: Nat, +cap: Nat, +hn: {List.length(&2, Nat, xs) == n : Nat}, +e1: {cap == pw(d) : Nat}, +e2: {Nat.is_le(n, cap) == True{} : Bool}) ->
  W(Xd.tree_rounds(d, Xd.to_leaves(List.append(&2, Nat, xs, Xd.pad(Nat.sub(cap, n), Nil{})), Nil{})), Nat.div(cap, 2n), xs, n, Xd.pad(Nat.sub(cap, n), Nil{})):
  +ys = List.append(&2, Nat, xs, Xd.pad(Nat.sub(cap, n), Nil{}))
  +L = Xd.to_leaves(ys, Nil{})
  tab_r(xs, n, d, cap, ys, L, Xd.pad(Nat.sub(cap, n), Nil{}), hn, e1, e2, lf_cat(ys),
    tr_ok(d, L, 0n, Equal.trans(Nat, List.length(&2, Xd.Tree, L), List.length(&2, Nat, ys), pw(d), lf_len(ys), Equal.trans(Nat, List.length(&2, Nat, ys), cap, pw(d), ys_len(xs, n, cap, hn, e2), e1)), lf_all(ys)))

def Pn(+n: Nat) -> List<&2, Nat>:
  Xd.pad(Nat.sub(Pair.snd(Nat, Nat, Xd.depth_of(n)), n), Nil{})

def tab_fin(dc: Nat & Nat, +xs: List<&2, Nat>, +n: Nat, +hn: {List.length(&2, Nat, xs) == n : Nat}, ok: DepthOK(dc, n)) ->
  TabW(Xd.tab_make.fin(xs, n, dc), xs, n, Xd.pad(Nat.sub(Pair.snd(Nat, Nat, dc), n), Nil{})):
  match dc:
    case (+d, +cap):
      match ok:
        case (e1, e2):
          tabm_go(xs, n, d, cap, hn, e1, e2)

def tab_ok(+xs: List<&2, Nat>, +n: Nat, +hn: {List.length(&2, Nat, xs) == n : Nat}) -> TabW(Xd.tab_make(xs, n), xs, n, Pn(n)):
  tab_fin(Xd.depth_of(n), xs, n, hn, depth_ok(n, n, 1n, 0n, Nat.is_ge(1n, n), {==}, le_succ(n), {==}))

# Slices of a file, and the unchanged lines around a working group
# ----------------------------------------------------------------

def slice(+A: List<&2, Nat>, +i: Nat, +j: Nat) -> List<&2, Nat>:
  List.take(&2, Nat, List.drop(&2, Nat, A, i), Nat.sub(j, i))

def take_app(L: List<&2, Nat>, +a: Nat, +b: Nat) -> {List.append(&2, Nat, List.take(&2, Nat, L, a), List.take(&2, Nat, List.drop(&2, Nat, L, a), b)) == List.take(&2, Nat, L, Nat.add(a, b)) : List<&2, Nat>}:
  match L a:
    case Nil{} _:
      {==}
    case _ <> _ 0n:
      {==}
    case h <> t 1n+p:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => h <> z, List.append(&2, Nat, List.take(&2, Nat, t, p), List.take(&2, Nat, List.drop(&2, Nat, t, p), b)), List.take(&2, Nat, t, Nat.add(p, b)), take_app(t, p, b))

def drop_drop(A: List<&2, Nat>, +i: Nat, +c: Nat) -> {List.drop(&2, Nat, List.drop(&2, Nat, A, i), c) == List.drop(&2, Nat, A, Nat.add(i, c)) : List<&2, Nat>}:
  match A i:
    case Nil{} _:
      {==}
    case _ <> _ 0n:
      {==}
    case _ <> t 1n+p:
      drop_drop(t, p, c)

def sub_add3(+i: Nat, +j: Nat, +k: Nat, hij: {Nat.is_le(i, j) == True{} : Bool}, hjk: {Nat.is_le(j, k) == True{} : Bool}) ->
  {Nat.add(Nat.sub(j, i), Nat.sub(k, j)) == Nat.sub(k, i) : Nat}:
  match i j k:
    case 0n _ _:
      %sy(Nat, Nat.sub(j, 0n), j, sub_zero(j)) : {Nat.add(_, Nat.sub(k, j)) == Nat.sub(k, 0n) : Nat}
      %sy(Nat, Nat.sub(k, 0n), k, sub_zero(k)) : {Nat.add(j, Nat.sub(k, j)) == _ : Nat}
      add_sub(j, k, hjk)
    case 1n+p 0n _:
      ex_ft({Nat.add(Nat.sub(0n, 1n+p), Nat.sub(k, 0n)) == Nat.sub(k, 1n+p) : Nat}, hij)
    case 1n+p 1n+q 0n:
      ex_ft({Nat.add(Nat.sub(1n+q, 1n+p), Nat.sub(0n, 1n+q)) == Nat.sub(0n, 1n+p) : Nat}, hjk)
    case 1n+p 1n+q 1n+r:
      sub_add3(p, q, r, hij, hjk)

def sl_join(+A: List<&2, Nat>, +i: Nat, +j: Nat, +k: Nat, +hij: {Nat.is_le(i, j) == True{} : Bool}, +hjk: {Nat.is_le(j, k) == True{} : Bool}) ->
  {List.append(&2, Nat, slice(A, i, j), slice(A, j, k)) == slice(A, i, k) : List<&2, Nat>}:
  +L = List.drop(&2, Nat, A, i)
  +a = Nat.sub(j, i)
  +b = Nat.sub(k, j)
  %Equal.trans(List<&2, Nat>, List.drop(&2, Nat, L, a), List.drop(&2, Nat, A, Nat.add(i, a)), List.drop(&2, Nat, A, j), drop_drop(A, i, a), Equal.cong(Nat, List<&2, Nat>, z => List.drop(&2, Nat, A, z), Nat.add(i, a), j, add_sub(i, j, hij))) : {List.append(&2, Nat, List.take(&2, Nat, L, a), List.take(&2, Nat, _, b)) == List.take(&2, Nat, L, Nat.sub(k, i)) : List<&2, Nat>}
  %sub_add3(i, j, k, hij, hjk) : {List.append(&2, Nat, List.take(&2, Nat, L, a), List.take(&2, Nat, List.drop(&2, Nat, L, a), b)) == List.take(&2, Nat, L, _) : List<&2, Nat>}
  take_app(L, a, b)

def drop_cons(A: List<&2, Nat>, +i: Nat, +lt: {Nat.is_lt(i, List.length(&2, Nat, A)) == True{} : Bool}) -> {List.drop(&2, Nat, A, i) == nth(A, i) <> List.drop(&2, Nat, A, 1n+i) : List<&2, Nat>}:
  match A i:
    case Nil{} _:
      ex_ft({List.drop(&2, Nat, Nil{}, i) == nth(Nil{}, i) <> List.drop(&2, Nat, Nil{}, 1n+i) : List<&2, Nat>}, lt_zero_false(i, lt))
    case h <> t 0n:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => h <> z, t, List.drop(&2, Nat, t, 0n), sy(List<&2, Nat>, List.drop(&2, Nat, t, 0n), t, drop0(t)))
    case _ <> t 1n+p:
      drop_cons(t, p, lt)

def sub_self_succ(+j: Nat) -> {Nat.sub(1n+j, j) == 1n : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+q:
      sub_self_succ(q)

def sl_one(+A: List<&2, Nat>, +j: Nat, +lt: {Nat.is_lt(j, List.length(&2, Nat, A)) == True{} : Bool}) -> {slice(A, j, 1n+j) == [nth(A, j)] : List<&2, Nat>}:
  %sy(Nat, Nat.sub(1n+j, j), 1n, sub_self_succ(j)) : {List.take(&2, Nat, List.drop(&2, Nat, A, j), _) == [nth(A, j)] : List<&2, Nat>}
  %sy(List<&2, Nat>, List.drop(&2, Nat, A, j), nth(A, j) <> List.drop(&2, Nat, A, 1n+j), drop_cons(A, j, lt)) : {List.take(&2, Nat, _, 1n) == [nth(A, j)] : List<&2, Nat>}
  Equal.cong(List<&2, Nat>, List<&2, Nat>, z => nth(A, j) <> z, List.take(&2, Nat, List.drop(&2, Nat, A, 1n+j), 0n), Nil{}, take0(List.drop(&2, Nat, A, 1n+j)))

def sl_self(+A: List<&2, Nat>, +i: Nat) -> {slice(A, i, i) == Nil{} : List<&2, Nat>}:
  %sy(Nat, Nat.sub(i, i), 0n, sub_self(i)) : {List.take(&2, Nat, List.drop(&2, Nat, A, i), _) == Nil{} : List<&2, Nat>}
  take0(List.drop(&2, Nat, A, i))

def sl_snoc(+A: List<&2, Nat>, +i: Nat, +s1: Nat, +hi: {Nat.is_le(i, s1) == True{} : Bool}, +lt: {Nat.is_lt(s1, List.length(&2, Nat, A)) == True{} : Bool}) ->
  {slice(A, i, 1n+s1) == List.append(&2, Nat, slice(A, i, s1), [nth(A, s1)]) : List<&2, Nat>}:
  Equal.trans(List<&2, Nat>, slice(A, i, 1n+s1), List.append(&2, Nat, slice(A, i, s1), slice(A, s1, 1n+s1)), List.append(&2, Nat, slice(A, i, s1), [nth(A, s1)]),
    sy(List<&2, Nat>, List.append(&2, Nat, slice(A, i, s1), slice(A, s1, 1n+s1)), slice(A, i, 1n+s1), sl_join(A, i, s1, 1n+s1, hi, le_succ(s1))),
    Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, slice(A, i, s1), z), slice(A, s1, 1n+s1), [nth(A, s1)], sl_one(A, s1, lt)))

def sl_cons(+A: List<&2, Nat>, +i: Nat, +j: Nat, +h1: {Nat.is_le(1n+i, j) == True{} : Bool}, +h2: {Nat.is_le(j, List.length(&2, Nat, A)) == True{} : Bool}) ->
  {slice(A, i, j) == nth(A, i) <> slice(A, 1n+i, j) : List<&2, Nat>}:
  Equal.trans(List<&2, Nat>, slice(A, i, j), List.append(&2, Nat, slice(A, i, 1n+i), slice(A, 1n+i, j)), nth(A, i) <> slice(A, 1n+i, j),
    sy(List<&2, Nat>, List.append(&2, Nat, slice(A, i, 1n+i), slice(A, 1n+i, j)), slice(A, i, j), sl_join(A, i, 1n+i, j, le_succ(i), h1)),
    Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, z, slice(A, 1n+i, j)), slice(A, i, 1n+i), [nth(A, i)], sl_one(A, i, lt_of_le(i, List.length(&2, Nat, A), le_trans(1n+i, j, List.length(&2, Nat, A), h1, h2)))))

def Up(prev: List<&2, Xd.Grp>, +A: List<&2, Nat>, +s: Nat) -> List<&2, Nat>:
  match prev:
    case Nil{}:
      slice(A, 0n, s)
    case Xd.Grp{+ps, +pe} <> pt:
      List.append(&2, Nat, Up(pt, A, ps), slice(A, pe, s))

def Un(next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +at: Nat) -> List<&2, Nat>:
  match next:
    case Nil{}:
      slice(A, at, n)
    case Xd.Grp{+ns, +ne} <> nt:
      List.append(&2, Nat, slice(A, at, ns), Un(nt, A, n, ne))

def WfP(prev: List<&2, Xd.Grp>, +s: Nat) -> Bool:
  match prev:
    case Nil{}:
      True{}
    case Xd.Grp{+ps, +pe} <> pt:
      Bool.and(Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, s)), WfP(pt, ps))

def WfN(next: List<&2, Xd.Grp>, +e: Nat, +n: Nat) -> Bool:
  match next:
    case Nil{}:
      Nat.is_le(e, n)
    case Xd.Grp{+ns, +ne} <> nt:
      Bool.and(Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n))

def WN(next: List<&2, Xd.Grp>, +at: Nat, +n: Nat) -> Bool:
  match next:
    case Nil{}:
      Nat.is_le(at, n)
    case Xd.Grp{+ns, +ne} <> nt:
      Bool.and(Bool.and(Nat.is_le(at, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n))

def wfn_le(+next: List<&2, Xd.Grp>, +e: Nat, +n: Nat, +w: {WfN(next, e, n) == True{} : Bool}) -> {Nat.is_le(e, n) == True{} : Bool}:
  match next:
    case Nil{}:
      w
    case Xd.Grp{+ns, +ne} <> +nt:
      le_trans(e, ne, n,
        le_trans(e, ns, ne, le_down(e, ns, le_of_lt(e, ns, and_l(Nat.is_lt(e, ns), Nat.is_le(ns, ne), and_l(Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), w)))), and_r(Nat.is_lt(e, ns), Nat.is_le(ns, ne), and_l(Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), w))),
        wfn_le(nt, ne, n, and_r(Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), w)))

def up_snoc(prev: List<&2, Xd.Grp>, +A: List<&2, Nat>, +s1: Nat, +hA: {Nat.is_lt(s1, List.length(&2, Nat, A)) == True{} : Bool}, +wf: {WfP(prev, 1n+s1) == True{} : Bool}) ->
  {Up(prev, A, 1n+s1) == List.append(&2, Nat, Up(prev, A, s1), [nth(A, s1)]) : List<&2, Nat>}:
  match prev:
    case Nil{}:
      sl_snoc(A, 0n, s1, le_zero(s1), hA)
    case Xd.Grp{+ps, +pe} <> +pt:
      +le = {le_of_lt(pe, 1n+s1, and_r(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+s1), and_l(Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+s1)), WfP(pt, ps), wf))) : {Nat.is_le(pe, s1) == True{} : Bool}}
      Equal.trans(List<&2, Nat>, List.append(&2, Nat, Up(pt, A, ps), slice(A, pe, 1n+s1)), List.append(&2, Nat, Up(pt, A, ps), List.append(&2, Nat, slice(A, pe, s1), [nth(A, s1)])), List.append(&2, Nat, List.append(&2, Nat, Up(pt, A, ps), slice(A, pe, s1)), [nth(A, s1)]),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, Up(pt, A, ps), z), slice(A, pe, 1n+s1), List.append(&2, Nat, slice(A, pe, s1), [nth(A, s1)]), sl_snoc(A, pe, s1, le, hA)),
        sy(List<&2, Nat>, List.append(&2, Nat, List.append(&2, Nat, Up(pt, A, ps), slice(A, pe, s1)), [nth(A, s1)]), List.append(&2, Nat, Up(pt, A, ps), List.append(&2, Nat, slice(A, pe, s1), [nth(A, s1)])), app_assocN(Up(pt, A, ps), slice(A, pe, s1), [nth(A, s1)])))

def wn_of_wfn(next: List<&2, Xd.Grp>, +e: Nat, +n: Nat, +w: {WfN(next, 1n+e, n) == True{} : Bool}) -> {WN(next, 1n+e, n) == True{} : Bool}:
  match next:
    case Nil{}:
      w
    case Xd.Grp{+ns, +ne} <> +nt:
      +x = {and_l(Bool.and(Nat.is_lt(1n+e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), w) : {Bool.and(Nat.is_lt(1n+e, ns), Nat.is_le(ns, ne)) == True{} : Bool}}
      and_mk(Bool.and(Nat.is_le(1n+e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n),
        and_mk(Nat.is_le(1n+e, ns), Nat.is_le(ns, ne), le_down(1n+e, ns, le_of_lt(1n+e, ns, and_l(Nat.is_lt(1n+e, ns), Nat.is_le(ns, ne), x))), and_r(Nat.is_lt(1n+e, ns), Nat.is_le(ns, ne), x)),
        and_r(Bool.and(Nat.is_lt(1n+e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), w))

def wfn_down(next: List<&2, Xd.Grp>, +e: Nat, +n: Nat, +w: {WfN(next, 1n+e, n) == True{} : Bool}) -> {WfN(next, e, n) == True{} : Bool}:
  match next:
    case Nil{}:
      le_down(e, n, w)
    case Xd.Grp{+ns, +ne} <> +nt:
      +x = {and_l(Bool.and(Nat.is_lt(1n+e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), w) : {Bool.and(Nat.is_lt(1n+e, ns), Nat.is_le(ns, ne)) == True{} : Bool}}
      and_mk(Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n),
        and_mk(Nat.is_lt(e, ns), Nat.is_le(ns, ne), lt_of_le(e, ns, le_down(1n+e, ns, le_of_lt(1n+e, ns, and_l(Nat.is_lt(1n+e, ns), Nat.is_le(ns, ne), x)))), and_r(Nat.is_lt(1n+e, ns), Nat.is_le(ns, ne), x)),
        and_r(Bool.and(Nat.is_lt(1n+e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), w))

def un_cons(next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +e1: Nat, +hA: {Nat.is_le(n, List.length(&2, Nat, A)) == True{} : Bool}, +wn: {WN(next, 1n+e1, n) == True{} : Bool}) ->
  {Un(next, A, n, e1) == nth(A, e1) <> Un(next, A, n, 1n+e1) : List<&2, Nat>}:
  match next:
    case Nil{}:
      sl_cons(A, e1, n, wn, hA)
    case Xd.Grp{+ns, +ne} <> +nt:
      +x = {and_l(Bool.and(Nat.is_le(1n+e1, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), wn) : {Bool.and(Nat.is_le(1n+e1, ns), Nat.is_le(ns, ne)) == True{} : Bool}}
      +r = {and_r(Bool.and(Nat.is_le(1n+e1, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), wn) : {WfN(nt, ne, n) == True{} : Bool}}
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, z, Un(nt, A, n, ne)), slice(A, e1, ns), nth(A, e1) <> slice(A, 1n+e1, ns),
        sl_cons(A, e1, ns, and_l(Nat.is_le(1n+e1, ns), Nat.is_le(ns, ne), x),
          le_trans(ns, ne, List.length(&2, Nat, A), and_r(Nat.is_le(1n+e1, ns), Nat.is_le(ns, ne), x), le_trans(ne, n, List.length(&2, Nat, A), wfn_le(nt, ne, n, r), hA))))

def Val(prev: List<&2, Xd.Grp>, next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s: Nat, +e: Nat) -> List<&2, Nat>:
  List.append(&2, Nat, Up(prev, A, s), Un(next, A, n, e))

def val_up(+prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s1: Nat, +e1: Nat, +hA1: {Nat.is_lt(s1, List.length(&2, Nat, A)) == True{} : Bool}, +hA2: {Nat.is_le(n, List.length(&2, Nat, A)) == True{} : Bool},
  +wfp: {WfP(prev, 1n+s1) == True{} : Bool}, +wn: {WN(next, 1n+e1, n) == True{} : Bool}, +exy: {nth(A, s1) == nth(A, e1) : Nat}) ->
  {Val(prev, next, A, n, s1, e1) == Val(prev, next, A, n, 1n+s1, 1n+e1) : List<&2, Nat>}:
  +U = Up(prev, A, s1)
  +R = Un(next, A, n, 1n+e1)
  Equal.trans(List<&2, Nat>, List.append(&2, Nat, U, Un(next, A, n, e1)), List.append(&2, Nat, U, nth(A, e1) <> R), List.append(&2, Nat, Up(prev, A, 1n+s1), R),
    Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, U, z), Un(next, A, n, e1), nth(A, e1) <> R, un_cons(next, A, n, e1, hA2, wn)),
    Equal.trans(List<&2, Nat>, List.append(&2, Nat, U, nth(A, e1) <> R), List.append(&2, Nat, U, nth(A, s1) <> R), List.append(&2, Nat, Up(prev, A, 1n+s1), R),
      Equal.cong(Nat, List<&2, Nat>, z => List.append(&2, Nat, U, z <> R), nth(A, e1), nth(A, s1), sy(Nat, nth(A, s1), nth(A, e1), exy)),
      Equal.trans(List<&2, Nat>, List.append(&2, Nat, U, nth(A, s1) <> R), List.append(&2, Nat, List.append(&2, Nat, U, [nth(A, s1)]), R), List.append(&2, Nat, Up(prev, A, 1n+s1), R),
        sy(List<&2, Nat>, List.append(&2, Nat, List.append(&2, Nat, U, [nth(A, s1)]), R), List.append(&2, Nat, U, nth(A, s1) <> R), app_assocN(U, [nth(A, s1)], R)),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, z, R), List.append(&2, Nat, U, [nth(A, s1)]), Up(prev, A, 1n+s1), sy(List<&2, Nat>, Up(prev, A, 1n+s1), List.append(&2, Nat, U, [nth(A, s1)]), up_snoc(prev, A, s1, hA1, wfp))))))

def B(prev: List<&2, Xd.Grp>, next: List<&2, Xd.Grp>, +s: Nat, +e: Nat, +n: Nat) -> Bool:
  Bool.and(Bool.and(WfP(prev, s), Nat.is_le(s, e)), WfN(next, e, n))

def J(+prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s: Nat, +e: Nat, -U0: List<&2, Nat>) -> Data:
  {TW{B(prev, next, s, e, n), Val(prev, next, A, n, s, e)} == TW{True{}, U0} : TW}

def j_b(+prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s: Nat, +e: Nat, -U0: List<&2, Nat>, +j: J(prev, next, A, n, s, e, U0)) -> {B(prev, next, s, e, n) == True{} : Bool}:
  Equal.cong(TW, Bool, x => twa(x), TW{B(prev, next, s, e, n), Val(prev, next, A, n, s, e)}, TW{True{}, U0}, j)

def j_v(+prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s: Nat, +e: Nat, -U0: List<&2, Nat>, +j: J(prev, next, A, n, s, e, U0)) -> {Val(prev, next, A, n, s, e) == U0 : List<&2, Nat>}:
  Equal.cong(TW, List<&2, Nat>, x => twb(x), TW{B(prev, next, s, e, n), Val(prev, next, A, n, s, e)}, TW{True{}, U0}, j)

def j_mk(+prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s: Nat, +e: Nat, -U0: List<&2, Nat>, b: {B(prev, next, s, e, n) == True{} : Bool}, v: {Val(prev, next, A, n, s, e) == U0 : List<&2, Nat>}) -> J(prev, next, A, n, s, e, U0):
  tw_mk(B(prev, next, s, e, n), Val(prev, next, A, n, s, e), U0, b, v)

def StJ(st: Xd.St, +A: List<&2, Nat>, +n: Nat, -U0: List<&2, Nat>) -> Data:
  match st:
    case Xd.St{+s, +e, _, _, _, +prev, +next}:
      J(prev, next, A, n, s, e, U0)

def imp(x: Bool, y: Bool) -> Bool:
  match x:
    case True{}:
      y
    case False{}:
      True{}

def imp_t(x: Bool) -> {imp(x, True{}) == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def imp_refl(x: Bool) -> {imp(x, x) == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def imp3(a: Bool, +b: Bool, +c: Bool) -> {imp(Bool.and(Bool.and(a, b), c), a) == True{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      imp_t(Bool.and(b, c))

def gt0(+s: Nat, h: {Nat.is_gt(s, 0n) == True{} : Bool}) -> {Nat.is_le(1n, s) == True{} : Bool}:
  match s:
    case 0n:
      ex_ft({Nat.is_le(1n, 0n) == True{} : Bool}, h)
    case 1n+p:
      le_zero(p)

def pred_eq(+s: Nat, +h: {Nat.is_le(1n, s) == True{} : Bool}) -> {s == 1n+Nat.sub(s, 1n) : Nat}:
  Equal.trans(Nat, s, Nat.sub(s, 0n), 1n+Nat.sub(s, 1n), sy(Nat, Nat.sub(s, 0n), s, sub_zero(s)), sub_s(s, 0n, h))

def eq_le(+a: Nat, -b: Nat, e: {a == b : Nat}) -> {Nat.is_le(a, b) == True{} : Bool}:
  %e : {Nat.is_le(a, _) == True{} : Bool}
  le_refl(a)

def w_len(+t: Xd.Tree, +h: Nat, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +w: W(t, h, A, n, P)) -> {List.length(&2, Nat, A) == n : Nat}:
  +b = {Equal.cong(TW, Bool, x => twa(x), TW{wb(t, h, A, n), flat(t)}, TW{True{}, List.append(&2, Nat, A, P)}, w) : {wb(t, h, A, n) == True{} : Bool}}
  +b2 = {and_r(Bool.and(ip(t, ht(t)), hvb(ht(t), h)), Bool.and(Nat.is_eq(List.length(&2, Nat, A), n), Nat.is_le(n, pw(ht(t)))), b) : {Bool.and(Nat.is_eq(List.length(&2, Nat, A), n), Nat.is_le(n, pw(ht(t)))) == True{} : Bool}}
  nat_eq(List.length(&2, Nat, A), n, and_l(Nat.is_eq(List.length(&2, Nat, A), n), Nat.is_le(n, pw(ht(t))), b2))

def pred_lt(+x: Nat, +n: Nat, +hx: {Nat.is_le(1n, x) == True{} : Bool}, hn: {Nat.is_le(x, n) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(x, 1n), n) == True{} : Bool}:
  lt_of_le(Nat.sub(x, 1n), n, cast_le(1n+Nat.sub(x, 1n), x, n, pred_eq(x, hx), hn))

def up_nm(+prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s1: Nat, +e1: Nat, -U0: List<&2, Nat>, +lnA: {List.length(&2, Nat, A) == n : Nat}, +hs1: {Nat.is_lt(s1, n) == True{} : Bool},
  +j: J(prev, next, A, n, 1n+s1, 1n+e1, U0), +exy: {nth(A, s1) == nth(A, e1) : Nat}, +wfp2: {WfP(prev, s1) == True{} : Bool}) ->
  J(prev, next, A, n, s1, e1, U0):
  +b = j_b(prev, next, A, n, 1n+s1, 1n+e1, U0, j)
  +b1 = {and_l(Bool.and(WfP(prev, 1n+s1), Nat.is_le(1n+s1, 1n+e1)), WfN(next, 1n+e1, n), b) : {Bool.and(WfP(prev, 1n+s1), Nat.is_le(1n+s1, 1n+e1)) == True{} : Bool}}
  +wfp = {and_l(WfP(prev, 1n+s1), Nat.is_le(1n+s1, 1n+e1), b1) : {WfP(prev, 1n+s1) == True{} : Bool}}
  +les = {and_r(WfP(prev, 1n+s1), Nat.is_le(1n+s1, 1n+e1), b1) : {Nat.is_le(s1, e1) == True{} : Bool}}
  +wfn = {and_r(Bool.and(WfP(prev, 1n+s1), Nat.is_le(1n+s1, 1n+e1)), WfN(next, 1n+e1, n), b) : {WfN(next, 1n+e1, n) == True{} : Bool}}
  j_mk(prev, next, A, n, s1, e1, U0,
    and_mk(Bool.and(WfP(prev, s1), Nat.is_le(s1, e1)), WfN(next, e1, n), and_mk(WfP(prev, s1), Nat.is_le(s1, e1), wfp2, les), wfn_down(next, e1, n, wfn)),
    Equal.trans(List<&2, Nat>, Val(prev, next, A, n, s1, e1), Val(prev, next, A, n, 1n+s1, 1n+e1), U0,
      val_up(prev, next, A, n, s1, e1, nc_cast2(s1, n, List.length(&2, Nat, A), lnA, hs1), eq_le(n, List.length(&2, Nat, A), sy(Nat, List.length(&2, Nat, A), n, lnA)), wfp, wn_of_wfn(next, e1, n, wfn), exy),
      j_v(prev, next, A, n, 1n+s1, 1n+e1, U0, j)))

def merge_nil(+A: List<&2, Nat>, +pe: Nat, +s1: Nat, e: {pe == s1 : Nat}) -> {slice(A, pe, s1) == Nil{} : List<&2, Nat>}:
  %sy(Nat, pe, s1, e) : {slice(A, _, s1) == Nil{} : List<&2, Nat>}
  sl_self(A, s1)

def up_merge(+ps: Nat, +pe: Nat, +pt: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s1: Nat, +e1: Nat, -U0: List<&2, Nat>, +lnA: {List.length(&2, Nat, A) == n : Nat}, +hs1: {Nat.is_lt(s1, n) == True{} : Bool},
  +j: J(Xd.Grp{ps, pe} <> pt, next, A, n, 1n+s1, 1n+e1, U0), +exy: {nth(A, s1) == nth(A, e1) : Nat}, +epe: {pe == s1 : Nat}) ->
  J(pt, next, A, n, ps, e1, U0):
  +G = {Xd.Grp{ps, pe} <> pt : List<&2, Xd.Grp>}
  +b = j_b(G, next, A, n, 1n+s1, 1n+e1, U0, j)
  +b1 = {and_l(Bool.and(WfP(G, 1n+s1), Nat.is_le(1n+s1, 1n+e1)), WfN(next, 1n+e1, n), b) : {Bool.and(WfP(G, 1n+s1), Nat.is_le(1n+s1, 1n+e1)) == True{} : Bool}}
  +wfp = {and_l(WfP(G, 1n+s1), Nat.is_le(1n+s1, 1n+e1), b1) : {WfP(G, 1n+s1) == True{} : Bool}}
  +les = {and_r(WfP(G, 1n+s1), Nat.is_le(1n+s1, 1n+e1), b1) : {Nat.is_le(s1, e1) == True{} : Bool}}
  +wfn = {and_r(Bool.and(WfP(G, 1n+s1), Nat.is_le(1n+s1, 1n+e1)), WfN(next, 1n+e1, n), b) : {WfN(next, 1n+e1, n) == True{} : Bool}}
  +rest = {and_r(Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+s1)), WfP(pt, ps), wfp) : {WfP(pt, ps) == True{} : Bool}}
  +lepp = {and_l(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+s1), and_l(Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+s1)), WfP(pt, ps), wfp)) : {Nat.is_le(ps, pe) == True{} : Bool}}
  +U = Up(pt, A, ps)
  +R = Un(next, A, n, e1)
  +nil = {merge_nil(A, pe, s1, epe) : {slice(A, pe, s1) == Nil{} : List<&2, Nat>}}
  j_mk(pt, next, A, n, ps, e1, U0,
    and_mk(Bool.and(WfP(pt, ps), Nat.is_le(ps, e1)), WfN(next, e1, n), and_mk(WfP(pt, ps), Nat.is_le(ps, e1), rest, le_trans(ps, s1, e1, cast_right(ps, s1, pe, epe, lepp), les)), wfn_down(next, e1, n, wfn)),
    Equal.trans(List<&2, Nat>, List.append(&2, Nat, U, R), List.append(&2, Nat, List.append(&2, Nat, U, slice(A, pe, s1)), R), U0,
      Equal.trans(List<&2, Nat>, List.append(&2, Nat, U, R), List.append(&2, Nat, List.append(&2, Nat, U, Nil{}), R), List.append(&2, Nat, List.append(&2, Nat, U, slice(A, pe, s1)), R),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, z, R), U, List.append(&2, Nat, U, Nil{}), sy(List<&2, Nat>, List.append(&2, Nat, U, Nil{}), U, app_nil(&2, Nat, U))),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, List.append(&2, Nat, U, z), R), Nil{}, slice(A, pe, s1), sy(List<&2, Nat>, slice(A, pe, s1), Nil{}, nil))),
      Equal.trans(List<&2, Nat>, Val(G, next, A, n, s1, e1), Val(G, next, A, n, 1n+s1, 1n+e1), U0,
        val_up(G, next, A, n, s1, e1, nc_cast2(s1, n, List.length(&2, Nat, A), lnA, hs1), eq_le(n, List.length(&2, Nat, A), sy(Nat, List.length(&2, Nat, A), n, lnA)), wfp, wn_of_wfn(next, e1, n, wfn), exy),
        j_v(G, next, A, n, 1n+s1, 1n+e1, U0, j))))

def j_pre(+prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s: Nat, +e: Nat, -U0: List<&2, Nat>, +j: J(prev, next, A, n, s, e, U0), +hs: {Nat.is_le(1n, s) == True{} : Bool}, +he: {Nat.is_le(1n, e) == True{} : Bool}) ->
  J(prev, next, A, n, 1n+Nat.sub(s, 1n), 1n+Nat.sub(e, 1n), U0):
  %pred_eq(s, hs) : J(prev, next, A, n, _, 1n+Nat.sub(e, 1n), U0)
  %pred_eq(e, he) : J(prev, next, A, n, s, _, U0)
  j

def hse(+prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s: Nat, +e: Nat, -U0: List<&2, Nat>, +j: J(prev, next, A, n, s, e, U0)) -> {Nat.is_le(s, e) == True{} : Bool}:
  +b = j_b(prev, next, A, n, s, e, U0, j)
  and_r(WfP(prev, s), Nat.is_le(s, e), and_l(Bool.and(WfP(prev, s), Nat.is_le(s, e)), WfN(next, e, n), b))

def hen(+prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s: Nat, +e: Nat, -U0: List<&2, Nat>, +j: J(prev, next, A, n, s, e, U0)) -> {Nat.is_le(e, n) == True{} : Bool}:
  +b = j_b(prev, next, A, n, s, e, U0, j)
  wfn_le(next, e, n, and_r(Bool.and(WfP(prev, s), Nat.is_le(s, e)), WfN(next, e, n), b))

def exy_gen(+t: Xd.Tree, +h: Nat, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +w: W(t, h, A, n, P), +i: Nat, +j: Nat, +hi: {Nat.is_lt(i, n) == True{} : Bool}, +hj: {Nat.is_lt(j, n) == True{} : Bool}, +eq: {Nat.is_eq(Xd.tree_get(t, h, i), Xd.tree_get(t, h, j)) == True{} : Bool}) ->
  {nth(A, i) == nth(A, j) : Nat}:
  Equal.trans(Nat, nth(A, i), Xd.tree_get(t, h, i), nth(A, j),
    sy(Nat, Xd.tree_get(t, h, i), nth(A, i), lookup(t, h, A, n, P, w, i, hi)),
    Equal.trans(Nat, Xd.tree_get(t, h, i), Xd.tree_get(t, h, j), nth(A, j), nat_eq(Xd.tree_get(t, h, i), Xd.tree_get(t, h, j), eq), lookup(t, h, A, n, P, w, j, hj)))

def su_nm(+prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +ta: Xd.Tree, +ha: Nat, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), +s: Nat, +e: Nat, -U0: List<&2, Nat>, +j: J(prev, next, A, n, s, e, U0), +cu: {Xd.can_up(ta, ha, s, e) == True{} : Bool}, +wfp2: {WfP(prev, Nat.sub(s, 1n)) == True{} : Bool}) ->
  J(prev, next, A, n, Nat.sub(s, 1n), Nat.sub(e, 1n), U0):
  +gi = Nat.is_gt(s, 0n)
  +eqi = Nat.is_eq(Xd.tree_get(ta, ha, Nat.sub(s, 1n)), Xd.tree_get(ta, ha, Nat.sub(e, 1n)))
  +hs = gt0(s, and_l(gi, eqi, cu))
  +ss = hse(prev, next, A, n, s, e, U0, j)
  +he = {le_trans(1n, s, e, hs, ss) : {Nat.is_le(1n, e) == True{} : Bool}}
  +en = hen(prev, next, A, n, s, e, U0, j)
  +hs1 = pred_lt(s, n, hs, le_trans(s, e, n, ss, en))
  +he1 = pred_lt(e, n, he, en)
  up_nm(prev, next, A, n, Nat.sub(s, 1n), Nat.sub(e, 1n), U0, w_len(ta, ha, A, n, P, w), hs1, j_pre(prev, next, A, n, s, e, U0, j, hs, he),
    exy_gen(ta, ha, A, n, P, w, Nat.sub(s, 1n), Nat.sub(e, 1n), hs1, he1, and_r(gi, eqi, cu)), wfp2)

def su_m(+ps: Nat, +pe: Nat, +pt: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +ta: Xd.Tree, +ha: Nat, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), +s: Nat, +e: Nat, -U0: List<&2, Nat>, +j: J(Xd.Grp{ps, pe} <> pt, next, A, n, s, e, U0), +cu: {Xd.can_up(ta, ha, s, e) == True{} : Bool}, +epe: {pe == Nat.sub(s, 1n) : Nat}) ->
  J(pt, next, A, n, ps, Nat.sub(e, 1n), U0):
  +G = {Xd.Grp{ps, pe} <> pt : List<&2, Xd.Grp>}
  +gi = Nat.is_gt(s, 0n)
  +eqi = Nat.is_eq(Xd.tree_get(ta, ha, Nat.sub(s, 1n)), Xd.tree_get(ta, ha, Nat.sub(e, 1n)))
  +hs = gt0(s, and_l(gi, eqi, cu))
  +ss = hse(G, next, A, n, s, e, U0, j)
  +he = {le_trans(1n, s, e, hs, ss) : {Nat.is_le(1n, e) == True{} : Bool}}
  +en = hen(G, next, A, n, s, e, U0, j)
  +hs1 = pred_lt(s, n, hs, le_trans(s, e, n, ss, en))
  +he1 = pred_lt(e, n, he, en)
  up_merge(ps, pe, pt, next, A, n, Nat.sub(s, 1n), Nat.sub(e, 1n), U0, w_len(ta, ha, A, n, P, w), hs1, j_pre(G, next, A, n, s, e, U0, j, hs, he),
    exy_gen(ta, ha, A, n, P, w, Nat.sub(s, 1n), Nat.sub(e, 1n), hs1, he1, and_r(gi, eqi, cu)), epe)

def wfp_cast(+prev: List<&2, Xd.Grp>, +s: Nat, +hs: {Nat.is_le(1n, s) == True{} : Bool}, w: {WfP(prev, s) == True{} : Bool}) -> {WfP(prev, 1n+Nat.sub(s, 1n)) == True{} : Bool}:
  %pred_eq(s, hs) : {WfP(prev, _) == True{} : Bool}
  w

def wfp_down(+ps: Nat, +pe: Nat, +pt: List<&2, Xd.Grp>, +s1: Nat, +w: {WfP(Xd.Grp{ps, pe} <> pt, 1n+s1) == True{} : Bool}, +ne: {Nat.is_eq(pe, s1) == False{} : Bool}) ->
  {WfP(Xd.Grp{ps, pe} <> pt, s1) == True{} : Bool}:
  +x = {and_l(Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+s1)), WfP(pt, ps), w) : {Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+s1)) == True{} : Bool}}
  and_mk(Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, s1)), WfP(pt, ps),
    and_mk(Nat.is_le(ps, pe), Nat.is_lt(pe, s1), and_l(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+s1), x),
      lt_of_le(pe, s1, le_ne_lt(pe, s1, le_of_lt(pe, 1n+s1, and_r(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+s1), x)), ne))),
    and_r(Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+s1)), WfP(pt, ps), w))

def su_wf(+ps: Nat, +pe: Nat, +pt: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s: Nat, +e: Nat, -U0: List<&2, Nat>, +j: J(Xd.Grp{ps, pe} <> pt, next, A, n, s, e, U0), +hs: {Nat.is_le(1n, s) == True{} : Bool}, +ec: {Nat.is_eq(pe, Nat.sub(s, 1n)) == False{} : Bool}) ->
  {WfP(Xd.Grp{ps, pe} <> pt, Nat.sub(s, 1n)) == True{} : Bool}:
  +G = {Xd.Grp{ps, pe} <> pt : List<&2, Xd.Grp>}
  +b = j_b(G, next, A, n, s, e, U0, j)
  wfp_down(ps, pe, pt, Nat.sub(s, 1n), wfp_cast(G, s, hs, and_l(WfP(G, s), Nat.is_le(s, e), and_l(Bool.and(WfP(G, s), Nat.is_le(s, e)), WfN(next, e, n), b))), ec)

def imp_mu(+ta: Xd.Tree, +ha: Nat, +tg: Xd.Tree, +hg: Nat, +target: Nat, +until_go: Bool, +s: Nat, +e: Nat, +k: Nat) ->
  {imp(Xd.more_up(ta, ha, tg, hg, target, until_go, s, e, k), Xd.can_up(ta, ha, s, e)) == True{} : Bool}:
  imp3(Xd.can_up(ta, ha, s, e), Nat.is_gt(e, target), Bool.or(Bool.not(until_go), Bool.not(Xd.go_flag(tg, hg, k))))

def su_cons(c: Bool, +ps: Nat, +pe: Nat, +pt: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +ta: Xd.Tree, +ha: Nat, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), +s: Nat, +e: Nat, -U0: List<&2, Nat>, +ec: {Nat.is_eq(pe, Nat.sub(s, 1n)) == c : Bool},
  +j: J(Xd.Grp{ps, pe} <> pt, next, A, n, s, e, U0), +cu: {Xd.can_up(ta, ha, s, e) == True{} : Bool}) ->
  J(Xd.pop_prev(c, ps, pe, pt), next, A, n, Xd.nat_pick(c, ps, Nat.sub(s, 1n)), Nat.sub(e, 1n), U0):
  match c:
    case True{}:
      su_m(ps, pe, pt, next, ta, ha, A, n, P, w, s, e, U0, j, cu, nat_eq(pe, Nat.sub(s, 1n), ec))
    case False{}:
      su_nm(Xd.Grp{ps, pe} <> pt, next, ta, ha, A, n, P, w, s, e, U0, j, cu, su_wf(ps, pe, pt, next, A, n, s, e, U0, j, gt0(s, and_l(Nat.is_gt(s, 0n), Nat.is_eq(Xd.tree_get(ta, ha, Nat.sub(s, 1n)), Xd.tree_get(ta, ha, Nat.sub(e, 1n))), cu)), ec))

def su_ok(f: Nat, can: Bool, prev: List<&2, Xd.Grp>, +ta: Xd.Tree, +ha: Nat, +tg: Xd.Tree, +hg: Nat, +target: Nat, +until_go: Bool, +s: Nat, +e: Nat, +k: Nat, +em: Nat, +ee: Nat, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>,
  +j: J(prev, next, A, n, s, e, U0), +hc: {imp(can, Xd.can_up(ta, ha, s, e)) == True{} : Bool}) ->
  StJ(Xd.su.go(f, can, prev, ta, ha, tg, hg, target, until_go, s, e, k, em, ee, next), A, n, U0):
  match f can prev:
    case 0n True{} _:
      j
    case 0n False{} _:
      j
    case 1n+p False{} _:
      j
    case 1n+p True{} Nil{}:
      su_ok(p, Xd.more_up(ta, ha, tg, hg, target, until_go, Nat.sub(s, 1n), Nat.sub(e, 1n), Nat.sub(k, 1n)), Nil{}, ta, ha, tg, hg, target, until_go, Nat.sub(s, 1n), Nat.sub(e, 1n), Nat.sub(k, 1n), em, ee, next, A, n, P, w, U0,
        su_nm(Nil{}, next, ta, ha, A, n, P, w, s, e, U0, j, hc, {==}),
        imp_mu(ta, ha, tg, hg, target, until_go, Nat.sub(s, 1n), Nat.sub(e, 1n), Nat.sub(k, 1n)))
    case 1n+p True{} Xd.Grp{+ps, +pe} <> +pt:
      su_ok(p, Xd.more_up(ta, ha, tg, hg, target, until_go, Xd.nat_pick(Nat.is_eq(pe, Nat.sub(s, 1n)), ps, Nat.sub(s, 1n)), Nat.sub(e, 1n), Nat.sub(k, 1n)), Xd.pop_prev(Nat.is_eq(pe, Nat.sub(s, 1n)), ps, pe, pt), ta, ha, tg, hg, target, until_go, Xd.nat_pick(Nat.is_eq(pe, Nat.sub(s, 1n)), ps, Nat.sub(s, 1n)), Nat.sub(e, 1n), Nat.sub(k, 1n), em, ee, next, A, n, P, w, U0,
        su_cons(Nat.is_eq(pe, Nat.sub(s, 1n)), ps, pe, pt, next, ta, ha, A, n, P, w, s, e, U0, {==}, j, hc),
        imp_mu(ta, ha, tg, hg, target, until_go, Xd.nat_pick(Nat.is_eq(pe, Nat.sub(s, 1n)), ps, Nat.sub(s, 1n)), Nat.sub(e, 1n), Nat.sub(k, 1n)))

def wfp_mono(prev: List<&2, Xd.Grp>, +s: Nat, +s2: Nat, +h: {Nat.is_le(s, s2) == True{} : Bool}, +w: {WfP(prev, s) == True{} : Bool}) -> {WfP(prev, s2) == True{} : Bool}:
  match prev:
    case Nil{}:
      {==}
    case Xd.Grp{+ps, +pe} <> +pt:
      +x = {and_l(Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, s)), WfP(pt, ps), w) : {Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, s)) == True{} : Bool}}
      and_mk(Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, s2)), WfP(pt, ps),
        and_mk(Nat.is_le(ps, pe), Nat.is_lt(pe, s2), and_l(Nat.is_le(ps, pe), Nat.is_lt(pe, s), x), lt_le_lt(pe, s, s2, and_r(Nat.is_le(ps, pe), Nat.is_lt(pe, s), x), h)),
        and_r(Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, s)), WfP(pt, ps), w))

def down_nm(+prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s: Nat, +e: Nat, -U0: List<&2, Nat>, +lnA: {List.length(&2, Nat, A) == n : Nat}, +hs: {Nat.is_lt(s, n) == True{} : Bool},
  +j: J(prev, next, A, n, s, e, U0), +exy: {nth(A, s) == nth(A, e) : Nat}, +wfn2: {WfN(next, 1n+e, n) == True{} : Bool}) ->
  J(prev, next, A, n, 1n+s, 1n+e, U0):
  +b = j_b(prev, next, A, n, s, e, U0, j)
  +b1 = {and_l(Bool.and(WfP(prev, s), Nat.is_le(s, e)), WfN(next, e, n), b) : {Bool.and(WfP(prev, s), Nat.is_le(s, e)) == True{} : Bool}}
  +wfp1 = {wfp_mono(prev, s, 1n+s, le_succ(s), and_l(WfP(prev, s), Nat.is_le(s, e), b1)) : {WfP(prev, 1n+s) == True{} : Bool}}
  j_mk(prev, next, A, n, 1n+s, 1n+e, U0,
    and_mk(Bool.and(WfP(prev, 1n+s), Nat.is_le(1n+s, 1n+e)), WfN(next, 1n+e, n), and_mk(WfP(prev, 1n+s), Nat.is_le(1n+s, 1n+e), wfp1, and_r(WfP(prev, s), Nat.is_le(s, e), b1)), wfn2),
    Equal.trans(List<&2, Nat>, Val(prev, next, A, n, 1n+s, 1n+e), Val(prev, next, A, n, s, e), U0,
      sy(List<&2, Nat>, Val(prev, next, A, n, s, e), Val(prev, next, A, n, 1n+s, 1n+e), val_up(prev, next, A, n, s, e, nc_cast2(s, n, List.length(&2, Nat, A), lnA, hs), eq_le(n, List.length(&2, Nat, A), sy(Nat, List.length(&2, Nat, A), n, lnA)), wfp1, wn_of_wfn(next, e, n, wfn2), exy)),
      j_v(prev, next, A, n, s, e, U0, j)))

def sl_ns(+A: List<&2, Nat>, +e: Nat, +ns: Nat, ens: {ns == 1n+e : Nat}, +lt: {Nat.is_lt(e, List.length(&2, Nat, A)) == True{} : Bool}) -> {slice(A, e, ns) == [nth(A, e)] : List<&2, Nat>}:
  %sy(Nat, ns, 1n+e, ens) : {slice(A, e, _) == [nth(A, e)] : List<&2, Nat>}
  sl_one(A, e, lt)

def down_merge(+prev: List<&2, Xd.Grp>, +ns: Nat, +ne: Nat, +nt: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s: Nat, +e: Nat, -U0: List<&2, Nat>, +lnA: {List.length(&2, Nat, A) == n : Nat}, +hs: {Nat.is_lt(s, n) == True{} : Bool}, +he: {Nat.is_lt(e, n) == True{} : Bool},
  +j: J(prev, Xd.Grp{ns, ne} <> nt, A, n, s, e, U0), +exy: {nth(A, s) == nth(A, e) : Nat}, +ens: {ns == 1n+e : Nat}) ->
  J(prev, nt, A, n, 1n+s, ne, U0):
  +G = {Xd.Grp{ns, ne} <> nt : List<&2, Xd.Grp>}
  +b = j_b(prev, G, A, n, s, e, U0, j)
  +b1 = {and_l(Bool.and(WfP(prev, s), Nat.is_le(s, e)), WfN(G, e, n), b) : {Bool.and(WfP(prev, s), Nat.is_le(s, e)) == True{} : Bool}}
  +wG = {and_r(Bool.and(WfP(prev, s), Nat.is_le(s, e)), WfN(G, e, n), b) : {WfN(G, e, n) == True{} : Bool}}
  +x = {and_l(Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), wG) : {Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)) == True{} : Bool}}
  +rest = {and_r(Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), wG) : {WfN(nt, ne, n) == True{} : Bool}}
  +wfp1 = {wfp_mono(prev, s, 1n+s, le_succ(s), and_l(WfP(prev, s), Nat.is_le(s, e), b1)) : {WfP(prev, 1n+s) == True{} : Bool}}
  +les = {and_r(WfP(prev, s), Nat.is_le(s, e), b1) : {Nat.is_le(1n+s, 1n+e) == True{} : Bool}}
  +U = Up(prev, A, s)
  +R = Un(nt, A, n, ne)
  j_mk(prev, nt, A, n, 1n+s, ne, U0,
    and_mk(Bool.and(WfP(prev, 1n+s), Nat.is_le(1n+s, ne)), WfN(nt, ne, n),
      and_mk(WfP(prev, 1n+s), Nat.is_le(1n+s, ne), wfp1, le_trans(1n+s, ns, ne, cast_right(1n+s, ns, 1n+e, sy(Nat, ns, 1n+e, ens), les), and_r(Nat.is_lt(e, ns), Nat.is_le(ns, ne), x))), rest),
    Equal.trans(List<&2, Nat>, List.append(&2, Nat, Up(prev, A, 1n+s), R), List.append(&2, Nat, U, nth(A, s) <> R), U0,
      Equal.trans(List<&2, Nat>, List.append(&2, Nat, Up(prev, A, 1n+s), R), List.append(&2, Nat, List.append(&2, Nat, U, [nth(A, s)]), R), List.append(&2, Nat, U, nth(A, s) <> R),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, z, R), Up(prev, A, 1n+s), List.append(&2, Nat, U, [nth(A, s)]), up_snoc(prev, A, s, nc_cast2(s, n, List.length(&2, Nat, A), lnA, hs), wfp1)),
        app_assocN(U, [nth(A, s)], R)),
      Equal.trans(List<&2, Nat>, List.append(&2, Nat, U, nth(A, s) <> R), List.append(&2, Nat, U, List.append(&2, Nat, slice(A, e, ns), R)), U0,
        Equal.trans(List<&2, Nat>, List.append(&2, Nat, U, nth(A, s) <> R), List.append(&2, Nat, U, nth(A, e) <> R), List.append(&2, Nat, U, List.append(&2, Nat, slice(A, e, ns), R)),
          Equal.cong(Nat, List<&2, Nat>, z => List.append(&2, Nat, U, z <> R), nth(A, s), nth(A, e), exy),
          Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, U, List.append(&2, Nat, z, R)), [nth(A, e)], slice(A, e, ns), sy(List<&2, Nat>, slice(A, e, ns), [nth(A, e)], sl_ns(A, e, ns, ens, nc_cast2(e, n, List.length(&2, Nat, A), lnA, he))))),
        j_v(prev, G, A, n, s, e, U0, j))))

def le_lt_lt(+s: Nat, +e: Nat, +n: Nat, ss: {Nat.is_le(s, e) == True{} : Bool}, lte: {Nat.is_lt(e, n) == True{} : Bool}) -> {Nat.is_lt(s, n) == True{} : Bool}:
  lt_of_le(s, n, le_trans(1n+s, 1n+e, n, ss, le_of_lt(e, n, lte)))

def sd_nm(+prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +ta: Xd.Tree, +ha: Nat, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), +s: Nat, +e: Nat, -U0: List<&2, Nat>, +j: J(prev, next, A, n, s, e, U0), +cd: {Xd.can_down(ta, ha, n, s, e) == True{} : Bool}, +wfn2: {WfN(next, 1n+e, n) == True{} : Bool}) ->
  J(prev, next, A, n, Nat.add(s, 1n), Nat.add(e, 1n), U0):
  +lt = Nat.is_lt(e, n)
  +eqi = Nat.is_eq(Xd.tree_get(ta, ha, s), Xd.tree_get(ta, ha, e))
  +he = and_l(lt, eqi, cd)
  +hs = le_lt_lt(s, e, n, hse(prev, next, A, n, s, e, U0, j), he)
  %sy(Nat, Nat.add(s, 1n), 1n+s, add1(s)) : J(prev, next, A, n, _, Nat.add(e, 1n), U0)
  %sy(Nat, Nat.add(e, 1n), 1n+e, add1(e)) : J(prev, next, A, n, 1n+s, _, U0)
  down_nm(prev, next, A, n, s, e, U0, w_len(ta, ha, A, n, P, w), hs, j, exy_gen(ta, ha, A, n, P, w, s, e, hs, he, and_r(lt, eqi, cd)), wfn2)

def sd_m(+prev: List<&2, Xd.Grp>, +ns: Nat, +ne: Nat, +nt: List<&2, Xd.Grp>, +ta: Xd.Tree, +ha: Nat, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), +s: Nat, +e: Nat, -U0: List<&2, Nat>, +j: J(prev, Xd.Grp{ns, ne} <> nt, A, n, s, e, U0), +cd: {Xd.can_down(ta, ha, n, s, e) == True{} : Bool}, +ens: {ns == 1n+e : Nat}) ->
  J(prev, nt, A, n, Nat.add(s, 1n), ne, U0):
  +lt = Nat.is_lt(e, n)
  +eqi = Nat.is_eq(Xd.tree_get(ta, ha, s), Xd.tree_get(ta, ha, e))
  +he = and_l(lt, eqi, cd)
  +hs = le_lt_lt(s, e, n, hse(prev, Xd.Grp{ns, ne} <> nt, A, n, s, e, U0, j), he)
  %sy(Nat, Nat.add(s, 1n), 1n+s, add1(s)) : J(prev, nt, A, n, _, ne, U0)
  down_merge(prev, ns, ne, nt, A, n, s, e, U0, w_len(ta, ha, A, n, P, w), hs, he, j, exy_gen(ta, ha, A, n, P, w, s, e, hs, he, and_r(lt, eqi, cd)), ens)

def eq_comm_f(a: Nat, b: Nat, e: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      e
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      eq_comm_f(p, q, e)

def sd_ne2(+ns: Nat, +e: Nat, ec: {Nat.is_eq(ns, Nat.add(e, 1n)) == False{} : Bool}) -> {Nat.is_eq(ns, 1n+e) == False{} : Bool}:
  %add1(e) : {Nat.is_eq(ns, _) == False{} : Bool}
  ec

def sd_ne(+ns: Nat, +e: Nat, ec: {Nat.is_eq(ns, Nat.add(e, 1n)) == False{} : Bool}) -> {Nat.is_eq(1n+e, ns) == False{} : Bool}:
  eq_comm_f(ns, 1n+e, sd_ne2(ns, e, ec))

def sd_wf(+prev: List<&2, Xd.Grp>, +ns: Nat, +ne: Nat, +nt: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +s: Nat, +e: Nat, -U0: List<&2, Nat>, +j: J(prev, Xd.Grp{ns, ne} <> nt, A, n, s, e, U0), +ec: {Nat.is_eq(ns, Nat.add(e, 1n)) == False{} : Bool}) ->
  {WfN(Xd.Grp{ns, ne} <> nt, 1n+e, n) == True{} : Bool}:
  +G = {Xd.Grp{ns, ne} <> nt : List<&2, Xd.Grp>}
  +b = j_b(prev, G, A, n, s, e, U0, j)
  +wG = {and_r(Bool.and(WfP(prev, s), Nat.is_le(s, e)), WfN(G, e, n), b) : {WfN(G, e, n) == True{} : Bool}}
  +x = {and_l(Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), wG) : {Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)) == True{} : Bool}}
  +ne2 = {sd_ne(ns, e, ec) : {Nat.is_eq(1n+e, ns) == False{} : Bool}}
  and_mk(Bool.and(Nat.is_lt(1n+e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n),
    and_mk(Nat.is_lt(1n+e, ns), Nat.is_le(ns, ne), lt_of_le(1n+e, ns, le_ne_lt(1n+e, ns, le_of_lt(e, ns, and_l(Nat.is_lt(e, ns), Nat.is_le(ns, ne), x)), ne2)), and_r(Nat.is_lt(e, ns), Nat.is_le(ns, ne), x)),
    and_r(Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), wG))

def sd_cons(c: Bool, +ns: Nat, +ne: Nat, +nt: List<&2, Xd.Grp>, +prev: List<&2, Xd.Grp>, +ta: Xd.Tree, +ha: Nat, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), +s: Nat, +e: Nat, -U0: List<&2, Nat>, +ec: {Nat.is_eq(ns, Nat.add(e, 1n)) == c : Bool},
  +j: J(prev, Xd.Grp{ns, ne} <> nt, A, n, s, e, U0), +cd: {Xd.can_down(ta, ha, n, s, e) == True{} : Bool}) ->
  J(prev, Xd.pop_next(c, ns, ne, nt), A, n, Nat.add(s, 1n), Xd.nat_pick(c, ne, Nat.add(e, 1n)), U0):
  match c:
    case True{}:
      sd_m(prev, ns, ne, nt, ta, ha, A, n, P, w, s, e, U0, j, cd, Equal.trans(Nat, ns, Nat.add(e, 1n), 1n+e, nat_eq(ns, Nat.add(e, 1n), ec), add1(e)))
    case False{}:
      sd_nm(prev, Xd.Grp{ns, ne} <> nt, ta, ha, A, n, P, w, s, e, U0, j, cd, sd_wf(prev, ns, ne, nt, A, n, s, e, U0, j, ec))

def sd_ok(f: Nat, can: Bool, next: List<&2, Xd.Grp>, +ta: Xd.Tree, +ha: Nat, +tg: Xd.Tree, +hg: Nat, +n: Nat, +s: Nat, +e: Nat, +k: Nat, +em: Nat, +ee: Nat, +prev: List<&2, Xd.Grp>, +A: List<&2, Nat>, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>,
  +j: J(prev, next, A, n, s, e, U0), +hc: {imp(can, Xd.can_down(ta, ha, n, s, e)) == True{} : Bool}) ->
  StJ(Xd.sd.go(f, can, next, ta, ha, tg, hg, n, s, e, k, em, ee, prev), A, n, U0):
  match f can next:
    case 0n True{} _:
      j
    case 0n False{} _:
      j
    case 1n+p False{} _:
      j
    case 1n+p True{} Nil{}:
      sd_ok(p, Xd.can_down(ta, ha, n, Nat.add(s, 1n), Nat.add(e, 1n)), Nil{}, ta, ha, tg, hg, n, Nat.add(s, 1n), Nat.add(e, 1n), Nat.add(k, 1n), Xd.nat_pick(Xd.go_flag(tg, hg, Nat.add(k, 1n)), Nat.add(e, 1n), em), ee, prev, A, P, w, U0,
        sd_nm(prev, Nil{}, ta, ha, A, n, P, w, s, e, U0, j, hc, le_of_lt(e, n, and_l(Nat.is_lt(e, n), Nat.is_eq(Xd.tree_get(ta, ha, s), Xd.tree_get(ta, ha, e)), hc))),
        imp_refl(Xd.can_down(ta, ha, n, Nat.add(s, 1n), Nat.add(e, 1n))))
    case 1n+p True{} Xd.Grp{+ns, +ne} <> +nt:
      sd_ok(p, Xd.can_down(ta, ha, n, Nat.add(s, 1n), Xd.nat_pick(Nat.is_eq(ns, Nat.add(e, 1n)), ne, Nat.add(e, 1n))), Xd.pop_next(Nat.is_eq(ns, Nat.add(e, 1n)), ns, ne, nt), ta, ha, tg, hg, n, Nat.add(s, 1n), Xd.nat_pick(Nat.is_eq(ns, Nat.add(e, 1n)), ne, Nat.add(e, 1n)), Nat.add(k, 1n), Xd.nat_pick(Xd.go_flag(tg, hg, Nat.add(k, 1n)), Xd.nat_pick(Nat.is_eq(ns, Nat.add(e, 1n)), ne, Nat.add(e, 1n)), em), ee, prev, A, P, w, U0,
        sd_cons(Nat.is_eq(ns, Nat.add(e, 1n)), ns, ne, nt, prev, ta, ha, A, n, P, w, s, e, U0, {==}, j, hc),
        imp_refl(Xd.can_down(ta, ha, n, Nat.add(s, 1n), Xd.nat_pick(Nat.is_eq(ns, Nat.add(e, 1n)), ne, Nat.add(e, 1n)))))

def round_d_ok(st: Xd.St, +ta: Xd.Tree, +ha: Nat, +tg: Xd.Tree, +hg: Nat, +n: Nat, +A: List<&2, Nat>, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>, sj: StJ(st, A, n, U0)) ->
  StJ(Xd.round.down(ta, ha, tg, hg, n, st), A, n, U0):
  match st:
    case Xd.St{+s, +e, +k, _, _, +prev, +next}:
      sd_ok(n, Xd.can_down(ta, ha, n, s, e), next, ta, ha, tg, hg, n, s, e, k, Xd.nat_pick(Xd.go_flag(tg, hg, k), e, 0n), e, prev, A, P, w, U0, sj, imp_refl(Xd.can_down(ta, ha, n, s, e)))

def round_ok(st: Xd.St, +ta: Xd.Tree, +ha: Nat, +tg: Xd.Tree, +hg: Nat, +n: Nat, +A: List<&2, Nat>, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>, sj: StJ(st, A, n, U0)) ->
  StJ(Xd.round(ta, ha, tg, hg, n, st), A, n, U0):
  match st:
    case Xd.St{+s, +e, +k, _, _, +prev, +next}:
      round_d_ok(Xd.su(n, ta, ha, tg, hg, 0n, False{}, s, e, k, 0n, 0n, prev, next, Xd.can_up(ta, ha, s, e)), ta, ha, tg, hg, n, A, P, w, U0,
        su_ok(n, Xd.can_up(ta, ha, s, e), prev, ta, ha, tg, hg, 0n, False{}, s, e, k, 0n, 0n, next, A, n, P, w, U0, sj, imp_refl(Xd.can_up(ta, ha, s, e))))

def rounds_ok(f: Nat, +ta: Xd.Tree, +ha: Nat, +tg: Xd.Tree, +hg: Nat, +n: Nat, +st: Xd.St, again: Bool, +A: List<&2, Nat>, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>, +sj: StJ(st, A, n, U0)) ->
  StJ(Xd.rounds(f, ta, ha, tg, hg, n, st, again), A, n, U0):
  match f again:
    case 0n True{}:
      sj
    case 0n False{}:
      sj
    case 1n+p False{}:
      sj
    case 1n+p True{}:
      rounds_ok(p, ta, ha, tg, hg, n, Xd.round(ta, ha, tg, hg, n, st), Bool.not(Nat.is_eq(Xd.st_size(st), Xd.st_size(Xd.round(ta, ha, tg, hg, n, st)))), A, P, w, U0, round_ok(st, ta, ha, tg, hg, n, A, P, w, U0, sj))

def heur_ok(st: Xd.St, +ta: Xd.Tree, +ha: Nat, +tg: Xd.Tree, +hg: Nat, +target: Nat, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>, sj: StJ(st, A, n, U0)) ->
  StJ(Xd.heur_slide(ta, ha, tg, hg, target, st), A, n, U0):
  match st:
    case Xd.St{+s, +e, +k, +em, +ee, +prev, +next}:
      su_ok(e, Xd.more_up(ta, ha, tg, hg, target, False{}, s, e, k), prev, ta, ha, tg, hg, target, False{}, s, e, k, em, ee, next, A, n, P, w, U0, sj, imp_mu(ta, ha, tg, hg, target, False{}, s, e, k))

def align_ok(st: Xd.St, +ta: Xd.Tree, +ha: Nat, +tg: Xd.Tree, +hg: Nat, +A: List<&2, Nat>, +n: Nat, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>, sj: StJ(st, A, n, U0)) ->
  StJ(Xd.align_other(ta, ha, tg, hg, st), A, n, U0):
  match st:
    case Xd.St{+s, +e, +k, +em, +ee, +prev, +next}:
      su_ok(e, Xd.more_up(ta, ha, tg, hg, 0n, True{}, s, e, k), prev, ta, ha, tg, hg, 0n, True{}, s, e, k, em, ee, next, A, n, P, w, U0, sj, imp_mu(ta, ha, tg, hg, 0n, True{}, s, e, k))

def aeh_ok(st: Xd.St, +ta: Xd.Tree, +ha: Nat, +ti: Xd.Tree, +hi: Nat, +tg: Xd.Tree, +hg: Nat, +n: Nat, +A: List<&2, Nat>, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>, sj: StJ(st, A, n, U0)) ->
  StJ(Xd.after_em.heur(ta, ha, ti, hi, tg, hg, n, st), A, n, U0):
  match st:
    case Xd.St{+s, +e, +k, +em, +ee, +prev, +next}:
      heur_ok(Xd.St{s, e, k, em, ee, prev, next}, ta, ha, tg, hg, Xd.indent_shift(ti, hi, n, s, e, ee), A, n, P, w, U0, sj)

def after_ok(em: Nat, ind: Bool, +ta: Xd.Tree, +ha: Nat, +ti: Xd.Tree, +hi: Nat, +tg: Xd.Tree, +hg: Nat, +n: Nat, +st: Xd.St, +A: List<&2, Nat>, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>, +sj: StJ(st, A, n, U0)) ->
  StJ(Xd.after_em(em, ind, ta, ha, ti, hi, tg, hg, n, st), A, n, U0):
  match em ind:
    case 1n+_ True{}:
      align_ok(st, ta, ha, tg, hg, A, n, P, w, U0, sj)
    case 1n+_ False{}:
      align_ok(st, ta, ha, tg, hg, A, n, P, w, U0, sj)
    case 0n False{}:
      sj
    case 0n True{}:
      aeh_ok(st, ta, ha, ti, hi, tg, hg, n, A, P, w, U0, sj)

def chf_ok(same: Bool, em: Nat, ind: Bool, +ta: Xd.Tree, +ha: Nat, +ti: Xd.Tree, +hi: Nat, +tg: Xd.Tree, +hg: Nat, +n: Nat, +st: Xd.St, +A: List<&2, Nat>, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>, +sj: StJ(st, A, n, U0)) ->
  StJ(Xd.choose.fin(same, em, ind, ta, ha, ti, hi, tg, hg, n, st), A, n, U0):
  match same:
    case True{}:
      sj
    case False{}:
      after_ok(em, ind, ta, ha, ti, hi, tg, hg, n, st, A, P, w, U0, sj)

def choose_ok(st: Xd.St, ind: Bool, +ta: Xd.Tree, +ha: Nat, +ti: Xd.Tree, +hi: Nat, +tg: Xd.Tree, +hg: Nat, +n: Nat, +A: List<&2, Nat>, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>, +sj: StJ(st, A, n, U0)) ->
  StJ(Xd.choose(ind, ta, ha, ti, hi, tg, hg, n, st), A, n, U0):
  match st:
    case Xd.St{+s, +e, +k, +em, +ee, +prev, +next}:
      chf_ok(Nat.is_eq(e, ee), em, ind, ta, ha, ti, hi, tg, hg, n, Xd.St{s, e, k, em, ee, prev, next}, A, P, w, U0, sj)

def GJ(+G: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, -U0: List<&2, Nat>) -> Data:
  {TW{WfP(G, 1n+n), Up(G, A, n)} == TW{True{}, U0} : TW}

def CpJ(r: Xd.CpR, +A: List<&2, Nat>, +n: Nat, -U0: List<&2, Nat>) -> Data:
  match r:
    case Xd.CDone{+prev}:
      GJ(prev, A, n, U0)
    case Xd.CGo{st}:
      StJ(st, A, n, U0)

def sdone.go(next: List<&2, Xd.Grp>, +s: Nat, +e: Nat, +k: Nat, +prev: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, -U0: List<&2, Nat>, +wp: {WfP(prev, s) == True{} : Bool}, +ss: {Nat.is_le(s, e) == True{} : Bool}, +wf: {WfN(next, e, n) == True{} : Bool}, +v: {Val(prev, next, A, n, s, e) == U0 : List<&2, Nat>}) ->
  CpJ(Xd.st_next(e, k, Xd.Grp{s, e} <> prev, next), A, n, U0):
  match next:
    case Nil{}:
      tw_mk(Bool.and(Bool.and(Nat.is_le(s, e), Nat.is_lt(e, 1n+n)), WfP(prev, s)), Up(Xd.Grp{s, e} <> prev, A, n), U0,
        and_mk(Bool.and(Nat.is_le(s, e), Nat.is_lt(e, 1n+n)), WfP(prev, s), and_mk(Nat.is_le(s, e), Nat.is_lt(e, 1n+n), ss, lt_of_le(e, 1n+n, wf)), wp),
        v)
    case Xd.Grp{+ns, +ne} <> +nt:
      +x = {and_l(Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), wf) : {Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)) == True{} : Bool}}
      +G = {Xd.Grp{s, e} <> prev : List<&2, Xd.Grp>}
      j_mk(G, nt, A, n, ns, ne, U0,
        and_mk(Bool.and(WfP(G, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n),
          and_mk(WfP(G, ns), Nat.is_le(ns, ne),
            and_mk(Bool.and(Nat.is_le(s, e), Nat.is_lt(e, ns)), WfP(prev, s), and_mk(Nat.is_le(s, e), Nat.is_lt(e, ns), ss, and_l(Nat.is_lt(e, ns), Nat.is_le(ns, ne), x)), wp),
            and_r(Nat.is_lt(e, ns), Nat.is_le(ns, ne), x)),
          and_r(Bool.and(Nat.is_lt(e, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), wf)),
        Equal.trans(List<&2, Nat>, List.append(&2, Nat, List.append(&2, Nat, Up(prev, A, s), slice(A, e, ns)), Un(nt, A, n, ne)), List.append(&2, Nat, Up(prev, A, s), List.append(&2, Nat, slice(A, e, ns), Un(nt, A, n, ne))), U0,
          app_assocN(Up(prev, A, s), slice(A, e, ns), Un(nt, A, n, ne)), v))

def sdone(+next: List<&2, Xd.Grp>, +s: Nat, +e: Nat, +k: Nat, +prev: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, -U0: List<&2, Nat>, +j: J(prev, next, A, n, s, e, U0)) ->
  CpJ(Xd.st_next(e, k, Xd.Grp{s, e} <> prev, next), A, n, U0):
  +b = j_b(prev, next, A, n, s, e, U0, j)
  +v = j_v(prev, next, A, n, s, e, U0, j)
  +b1 = {and_l(Bool.and(WfP(prev, s), Nat.is_le(s, e)), WfN(next, e, n), b) : {Bool.and(WfP(prev, s), Nat.is_le(s, e)) == True{} : Bool}}
  +wf = {and_r(Bool.and(WfP(prev, s), Nat.is_le(s, e)), WfN(next, e, n), b) : {WfN(next, e, n) == True{} : Bool}}
  sdone.go(next, s, e, k, prev, A, n, U0, and_l(WfP(prev, s), Nat.is_le(s, e), b1), and_r(WfP(prev, s), Nat.is_le(s, e), b1), wf, v)

def st_done_ok(st: Xd.St, +A: List<&2, Nat>, +n: Nat, -U0: List<&2, Nat>, sj: StJ(st, A, n, U0)) -> CpJ(Xd.st_done(st), A, n, U0):
  match st:
    case Xd.St{+s, +e, +k, _, _, +prev, +next}:
      sdone(next, s, e, k, prev, A, n, U0, sj)

def step_ok(+st: Xd.St, +ind: Bool, +ta: Xd.Tree, +ha: Nat, +ti: Xd.Tree, +hi: Nat, +tg: Xd.Tree, +hg: Nat, +n: Nat, +A: List<&2, Nat>, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>, +sj: StJ(st, A, n, U0)) ->
  CpJ(Xd.step(ind, ta, ha, ti, hi, tg, hg, n, st), A, n, U0):
  +r = Xd.rounds(Nat.add(n, 2n), ta, ha, tg, hg, n, st, True{})
  st_done_ok(Xd.choose(ind, ta, ha, ti, hi, tg, hg, n, r), A, n, U0,
    choose_ok(r, ind, ta, ha, ti, hi, tg, hg, n, A, P, w, U0, rounds_ok(Nat.add(n, 2n), ta, ha, tg, hg, n, st, True{}, A, P, w, U0, sj)))

def up_ext(X: List<&2, Xd.Grp>, +A: List<&2, Nat>, +at: Nat, +b: Nat, +wf: {WfP(X, 1n+at) == True{} : Bool}, +le: {Nat.is_le(at, b) == True{} : Bool}) ->
  {List.append(&2, Nat, Up(X, A, at), slice(A, at, b)) == Up(X, A, b) : List<&2, Nat>}:
  match X:
    case Nil{}:
      sl_join(A, 0n, at, b, le_zero(at), le)
    case Xd.Grp{+ps, +pe} <> +pt:
      +x = {and_l(Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+at)), WfP(pt, ps), wf) : {Bool.and(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+at)) == True{} : Bool}}
      Equal.trans(List<&2, Nat>, List.append(&2, Nat, List.append(&2, Nat, Up(pt, A, ps), slice(A, pe, at)), slice(A, at, b)), List.append(&2, Nat, Up(pt, A, ps), List.append(&2, Nat, slice(A, pe, at), slice(A, at, b))), List.append(&2, Nat, Up(pt, A, ps), slice(A, pe, b)),
        app_assocN(Up(pt, A, ps), slice(A, pe, at), slice(A, at, b)),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, Up(pt, A, ps), z), List.append(&2, Nat, slice(A, pe, at), slice(A, at, b)), slice(A, pe, b), sl_join(A, pe, at, b, le_of_lt(pe, 1n+at, and_r(Nat.is_le(ps, pe), Nat.is_lt(pe, 1n+at), x)), le)))

def lt_self(+e: Nat) -> {Nat.is_lt(e, 1n+e) == True{} : Bool}:
  lt_of_le(e, 1n+e, le_refl(1n+e))

def app_nil_mid(+U: List<&2, Nat>, +x: List<&2, Nat>, +R: List<&2, Nat>, e: {x == Nil{} : List<&2, Nat>}) -> {List.append(&2, Nat, List.append(&2, Nat, U, x), R) == List.append(&2, Nat, U, R) : List<&2, Nat>}:
  %sy(List<&2, Nat>, x, Nil{}, e) : {List.append(&2, Nat, List.append(&2, Nat, U, _), R) == List.append(&2, Nat, U, R) : List<&2, Nat>}
  Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, z, R), List.append(&2, Nat, U, Nil{}), U, app_nil(&2, Nat, U))

def flush_go(next: List<&2, Xd.Grp>, +X: List<&2, Xd.Grp>, +at: Nat, +A: List<&2, Nat>, +n: Nat, -U0: List<&2, Nat>, +wx: {WfP(X, 1n+at) == True{} : Bool}, +wn: {WfN(next, at, n) == True{} : Bool}, +v: {List.append(&2, Nat, Up(X, A, at), Un(next, A, n, at)) == U0 : List<&2, Nat>}) ->
  GJ(List.reverse.go(&2, Xd.Grp, next, X), A, n, U0):
  match next:
    case Nil{}:
      tw_mk(WfP(X, 1n+n), Up(X, A, n), U0, wfp_mono(X, 1n+at, 1n+n, wn, wx),
        Equal.trans(List<&2, Nat>, Up(X, A, n), List.append(&2, Nat, Up(X, A, at), slice(A, at, n)), U0, sy(List<&2, Nat>, List.append(&2, Nat, Up(X, A, at), slice(A, at, n)), Up(X, A, n), up_ext(X, A, at, n, wx, wn)), v))
    case Xd.Grp{+ns, +ne} <> +nt:
      +x = {and_l(Bool.and(Nat.is_lt(at, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), wn) : {Bool.and(Nat.is_lt(at, ns), Nat.is_le(ns, ne)) == True{} : Bool}}
      +lt = {and_l(Nat.is_lt(at, ns), Nat.is_le(ns, ne), x) : {Nat.is_lt(at, ns) == True{} : Bool}}
      +le = {le_of_lt(at, ns, lt) : {Nat.is_le(1n+at, ns) == True{} : Bool}}
      +R = Un(nt, A, n, ne)
      flush_go(nt, Xd.Grp{ns, ne} <> X, ne, A, n, U0,
        and_mk(Bool.and(Nat.is_le(ns, ne), Nat.is_lt(ne, 1n+ne)), WfP(X, ns),
          and_mk(Nat.is_le(ns, ne), Nat.is_lt(ne, 1n+ne), and_r(Nat.is_lt(at, ns), Nat.is_le(ns, ne), x), lt_self(ne)),
          wfp_mono(X, 1n+at, ns, le, wx)),
        and_r(Bool.and(Nat.is_lt(at, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), wn),
        Equal.trans(List<&2, Nat>, List.append(&2, Nat, List.append(&2, Nat, Up(X, A, ns), slice(A, ne, ne)), R), List.append(&2, Nat, Up(X, A, ns), R), U0,
          app_nil_mid(Up(X, A, ns), slice(A, ne, ne), R, sl_self(A, ne)),
          Equal.trans(List<&2, Nat>, List.append(&2, Nat, Up(X, A, ns), R), List.append(&2, Nat, List.append(&2, Nat, Up(X, A, at), slice(A, at, ns)), R), U0,
            Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, z, R), Up(X, A, ns), List.append(&2, Nat, Up(X, A, at), slice(A, at, ns)), sy(List<&2, Nat>, List.append(&2, Nat, Up(X, A, at), slice(A, at, ns)), Up(X, A, ns), up_ext(X, A, at, ns, wx, le_down(at, ns, le)))),
            Equal.trans(List<&2, Nat>, List.append(&2, Nat, List.append(&2, Nat, Up(X, A, at), slice(A, at, ns)), R), List.append(&2, Nat, Up(X, A, at), List.append(&2, Nat, slice(A, at, ns), R)), U0,
              app_assocN(Up(X, A, at), slice(A, at, ns), R), v))))

def g_app_rev(+next: List<&2, Xd.Grp>, +acc: List<&2, Xd.Grp>, +X: List<&2, Xd.Grp>) -> {List.append(&2, Xd.Grp, List.reverse.go(&2, Xd.Grp, next, acc), X) == List.reverse.go(&2, Xd.Grp, next, List.append(&2, Xd.Grp, acc, X)) : List<&2, Xd.Grp>}:
  match next:
    case Nil{}:
      {==}
    case +g <> +nt:
      g_app_rev(nt, g <> acc, X)

def flush_st(+s: Nat, +e: Nat, +prev: List<&2, Xd.Grp>, +next: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, -U0: List<&2, Nat>, +j: J(prev, next, A, n, s, e, U0)) ->
  GJ(List.append(&2, Xd.Grp, List.reverse(&2, Xd.Grp, next), Xd.Grp{s, e} <> prev), A, n, U0):
  +G = {Xd.Grp{s, e} <> prev : List<&2, Xd.Grp>}
  %sy(List<&2, Xd.Grp>, List.append(&2, Xd.Grp, List.reverse(&2, Xd.Grp, next), G), List.reverse.go(&2, Xd.Grp, next, G), g_app_rev(next, Nil{}, G)) : GJ(_, A, n, U0)
  +b = j_b(prev, next, A, n, s, e, U0, j)
  +b1 = {and_l(Bool.and(WfP(prev, s), Nat.is_le(s, e)), WfN(next, e, n), b) : {Bool.and(WfP(prev, s), Nat.is_le(s, e)) == True{} : Bool}}
  flush_go(next, G, e, A, n, U0,
    and_mk(Bool.and(Nat.is_le(s, e), Nat.is_lt(e, 1n+e)), WfP(prev, s), and_mk(Nat.is_le(s, e), Nat.is_lt(e, 1n+e), and_r(WfP(prev, s), Nat.is_le(s, e), b1), lt_self(e)), and_l(WfP(prev, s), Nat.is_le(s, e), b1)),
    and_r(Bool.and(WfP(prev, s), Nat.is_le(s, e)), WfN(next, e, n), b),
    Equal.trans(List<&2, Nat>, List.append(&2, Nat, List.append(&2, Nat, Up(prev, A, s), slice(A, e, e)), Un(next, A, n, e)), List.append(&2, Nat, Up(prev, A, s), Un(next, A, n, e)), U0,
      app_nil_mid(Up(prev, A, s), slice(A, e, e), Un(next, A, n, e), sl_self(A, e)),
      j_v(prev, next, A, n, s, e, U0, j)))

def flush_ok(st: Xd.St, +A: List<&2, Nat>, +n: Nat, -U0: List<&2, Nat>, +sj: StJ(st, A, n, U0)) -> GJ(Xd.st_flush(st), A, n, U0):
  match st:
    case Xd.St{+s, +e, _, _, _, +prev, +next}:
      flush_st(s, e, prev, next, A, n, U0, sj)

def cp_ok(f: Nat, r: Xd.CpR, +ind: Bool, +ta: Xd.Tree, +ha: Nat, +ti: Xd.Tree, +hi: Nat, +tg: Xd.Tree, +hg: Nat, +n: Nat, +A: List<&2, Nat>, -P: List<&2, Nat>, +w: W(ta, ha, A, n, P), -U0: List<&2, Nat>, +cj: CpJ(r, A, n, U0)) ->
  GJ(Xd.cp(f, ind, ta, ha, ti, hi, tg, hg, n, r), A, n, U0):
  match f r:
    case 0n Xd.CDone{+prev}:
      cj
    case 1n+p Xd.CDone{+prev}:
      cj
    case 0n Xd.CGo{+st}:
      flush_ok(st, A, n, U0, cj)
    case 1n+p Xd.CGo{+st}:
      cp_ok(p, Xd.step(ind, ta, ha, ti, hi, tg, hg, n, st), ind, ta, ha, ti, hi, tg, hg, n, A, P, w, U0, step_ok(st, ind, ta, ha, ti, hi, tg, hg, n, A, P, w, U0, cj))

# From the flags to the groups
# ----------------------------

def Gen(mask: List<&2, Bool>, +i: Nat, +s: Nat, inside: Bool) -> List<&2, Xd.Grp>:
  match mask inside:
    case Nil{} True{}:
      Xd.Grp{s, i} <> Nil{}
    case Nil{} False{}:
      Nil{}
    case True{} <> t True{}:
      Gen(t, Nat.add(i, 1n), s, True{})
    case True{} <> t False{}:
      Gen(t, Nat.add(i, 1n), i, True{})
    case False{} <> t True{}:
      Xd.Grp{s, i} <> Gen(t, Nat.add(i, 1n), 0n, False{})
    case False{} <> t False{}:
      Gen(t, Nat.add(i, 1n), 0n, False{})

def groups_eq(mask: List<&2, Bool>, +i: Nat, +s: Nat, inside: Bool, +acc: List<&2, Xd.Grp>) -> {Xd.groups(mask, i, s, inside, acc) == List.reverse.go(&2, Xd.Grp, acc, Gen(mask, i, s, inside)) : List<&2, Xd.Grp>}:
  match mask inside:
    case Nil{} True{}:
      {==}
    case Nil{} False{}:
      {==}
    case True{} <> t True{}:
      groups_eq(t, Nat.add(i, 1n), s, True{}, acc)
    case True{} <> t False{}:
      groups_eq(t, Nat.add(i, 1n), i, True{}, acc)
    case False{} <> t True{}:
      groups_eq(t, Nat.add(i, 1n), 0n, False{}, Xd.Grp{s, i} <> acc)
    case False{} <> t False{}:
      groups_eq(t, Nat.add(i, 1n), 0n, False{}, acc)

def GS(+inside: Bool, +mask: List<&2, Bool>, +i: Nat, +s: Nat, +A: List<&2, Nat>, +n: Nat) -> Data:
  {TW{WN(Gen(mask, i, s, inside), Spec.pick(inside, s, i), n), Un(Gen(mask, i, s, inside), A, n, Spec.pick(inside, s, i))} == TW{True{}, um(List.drop(&2, Nat, A, i), mask)} : TW}

def wn_weak(G: List<&2, Xd.Grp>, +i: Nat, +n: Nat, +w: {WN(G, 1n+i, n) == True{} : Bool}) -> {WN(G, i, n) == True{} : Bool}:
  match G:
    case Nil{}:
      le_down(i, n, w)
    case Xd.Grp{+ns, +ne} <> +nt:
      +x = {and_l(Bool.and(Nat.is_le(1n+i, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), w) : {Bool.and(Nat.is_le(1n+i, ns), Nat.is_le(ns, ne)) == True{} : Bool}}
      and_mk(Bool.and(Nat.is_le(i, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n),
        and_mk(Nat.is_le(i, ns), Nat.is_le(ns, ne), le_down(i, ns, and_l(Nat.is_le(1n+i, ns), Nat.is_le(ns, ne), x)), and_r(Nat.is_le(1n+i, ns), Nat.is_le(ns, ne), x)),
        and_r(Bool.and(Nat.is_le(1n+i, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), w))

def wn_to_wfn(G: List<&2, Xd.Grp>, +i: Nat, +n: Nat, +w: {WN(G, 1n+i, n) == True{} : Bool}) -> {WfN(G, i, n) == True{} : Bool}:
  match G:
    case Nil{}:
      le_down(i, n, w)
    case Xd.Grp{+ns, +ne} <> +nt:
      +x = {and_l(Bool.and(Nat.is_le(1n+i, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), w) : {Bool.and(Nat.is_le(1n+i, ns), Nat.is_le(ns, ne)) == True{} : Bool}}
      and_mk(Bool.and(Nat.is_lt(i, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n),
        and_mk(Nat.is_lt(i, ns), Nat.is_le(ns, ne), lt_of_le(i, ns, and_l(Nat.is_le(1n+i, ns), Nat.is_le(ns, ne), x)), and_r(Nat.is_le(1n+i, ns), Nat.is_le(ns, ne), x)),
        and_r(Bool.and(Nat.is_le(1n+i, ns), Nat.is_le(ns, ne)), WfN(nt, ne, n), w))

def hlt_a(+i: Nat, +l: Nat, +n: Nat, hn: {Nat.add(i, 1n+l) == n : Nat}) -> {Nat.is_lt(i, n) == True{} : Bool}:
  %hn : {Nat.is_lt(i, _) == True{} : Bool}
  %sy(Nat, Nat.add(i, 1n+l), 1n+Nat.add(i, l), add_succ(i, l)) : {Nat.is_lt(i, _) == True{} : Bool}
  lt_of_le(i, 1n+Nat.add(i, l), le_add_r(i, l))

def hlt_of(+i: Nat, +l: Nat, +n: Nat, +A: List<&2, Nat>, hn: {Nat.add(i, 1n+l) == n : Nat}, lnA: {List.length(&2, Nat, A) == n : Nat}) -> {Nat.is_lt(i, List.length(&2, Nat, A)) == True{} : Bool}:
  nc_cast2(i, n, List.length(&2, Nat, A), lnA, hlt_a(i, l, n, hn))

def un_f(+G: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +i: Nat, +t: List<&2, Bool>, +lnA: {List.length(&2, Nat, A) == n : Nat}, +hlt: {Nat.is_lt(i, List.length(&2, Nat, A)) == True{} : Bool},
  +h: {TW{WN(G, 1n+i, n), Un(G, A, n, 1n+i)} == TW{True{}, um(List.drop(&2, Nat, A, 1n+i), t)} : TW}) ->
  {Un(G, A, n, i) == um(List.drop(&2, Nat, A, i), False{} <> t) : List<&2, Nat>}:
  +wn = {Equal.cong(TW, Bool, x => twa(x), TW{WN(G, 1n+i, n), Un(G, A, n, 1n+i)}, TW{True{}, um(List.drop(&2, Nat, A, 1n+i), t)}, h) : {WN(G, 1n+i, n) == True{} : Bool}}
  +v = {Equal.cong(TW, List<&2, Nat>, x => twb(x), TW{WN(G, 1n+i, n), Un(G, A, n, 1n+i)}, TW{True{}, um(List.drop(&2, Nat, A, 1n+i), t)}, h) : {Un(G, A, n, 1n+i) == um(List.drop(&2, Nat, A, 1n+i), t) : List<&2, Nat>}}
  Equal.trans(List<&2, Nat>, Un(G, A, n, i), nth(A, i) <> Un(G, A, n, 1n+i), um(List.drop(&2, Nat, A, i), False{} <> t),
    un_cons(G, A, n, i, eq_le(n, List.length(&2, Nat, A), sy(Nat, List.length(&2, Nat, A), n, lnA)), wn),
    Equal.trans(List<&2, Nat>, nth(A, i) <> Un(G, A, n, 1n+i), nth(A, i) <> um(List.drop(&2, Nat, A, 1n+i), t), um(List.drop(&2, Nat, A, i), False{} <> t),
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => nth(A, i) <> z, Un(G, A, n, 1n+i), um(List.drop(&2, Nat, A, 1n+i), t), v),
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => um(z, False{} <> t), nth(A, i) <> List.drop(&2, Nat, A, 1n+i), List.drop(&2, Nat, A, i), sy(List<&2, Nat>, List.drop(&2, Nat, A, i), nth(A, i) <> List.drop(&2, Nat, A, 1n+i), drop_cons(A, i, hlt)))))

def um_t(+A: List<&2, Nat>, +i: Nat, +t: List<&2, Bool>, +lt: {Nat.is_lt(i, List.length(&2, Nat, A)) == True{} : Bool}) -> {um(List.drop(&2, Nat, A, i), True{} <> t) == um(List.drop(&2, Nat, A, 1n+i), t) : List<&2, Nat>}:
  Equal.cong(List<&2, Nat>, List<&2, Nat>, z => um(z, True{} <> t), List.drop(&2, Nat, A, i), nth(A, i) <> List.drop(&2, Nat, A, 1n+i), drop_cons(A, i, lt))

def gs_cast(+G: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +i: Nat, +i1: Nat, +t: List<&2, Bool>, e: {i1 == 1n+i : Nat}, h: {TW{WN(G, i1, n), Un(G, A, n, i1)} == TW{True{}, um(List.drop(&2, Nat, A, i1), t)} : TW}) ->
  {TW{WN(G, 1n+i, n), Un(G, A, n, 1n+i)} == TW{True{}, um(List.drop(&2, Nat, A, 1n+i), t)} : TW}:
  %e : {TW{WN(G, _, n), Un(G, A, n, _)} == TW{True{}, um(List.drop(&2, Nat, A, _), t)} : TW}
  h

def case_ff(+G: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, +i: Nat, +t: List<&2, Bool>, +lnA: {List.length(&2, Nat, A) == n : Nat}, +hlt: {Nat.is_lt(i, List.length(&2, Nat, A)) == True{} : Bool}, +h: {TW{WN(G, 1n+i, n), Un(G, A, n, 1n+i)} == TW{True{}, um(List.drop(&2, Nat, A, 1n+i), t)} : TW}) ->
  {TW{WN(G, i, n), Un(G, A, n, i)} == TW{True{}, um(List.drop(&2, Nat, A, i), False{} <> t)} : TW}:
  tw_mk(WN(G, i, n), Un(G, A, n, i), um(List.drop(&2, Nat, A, i), False{} <> t),
    wn_weak(G, i, n, Equal.cong(TW, Bool, x => twa(x), TW{WN(G, 1n+i, n), Un(G, A, n, 1n+i)}, TW{True{}, um(List.drop(&2, Nat, A, 1n+i), t)}, h)),
    un_f(G, A, n, i, t, lnA, hlt, h))

def case_ft(+G: List<&2, Xd.Grp>, +s: Nat, +A: List<&2, Nat>, +n: Nat, +i: Nat, +t: List<&2, Bool>, +lnA: {List.length(&2, Nat, A) == n : Nat}, +hlt: {Nat.is_lt(i, List.length(&2, Nat, A)) == True{} : Bool}, +hs: {Nat.is_le(s, i) == True{} : Bool}, +h: {TW{WN(G, 1n+i, n), Un(G, A, n, 1n+i)} == TW{True{}, um(List.drop(&2, Nat, A, 1n+i), t)} : TW}) ->
  {TW{WN(Xd.Grp{s, i} <> G, s, n), Un(Xd.Grp{s, i} <> G, A, n, s)} == TW{True{}, um(List.drop(&2, Nat, A, i), False{} <> t)} : TW}:
  tw_mk(WN(Xd.Grp{s, i} <> G, s, n), Un(Xd.Grp{s, i} <> G, A, n, s), um(List.drop(&2, Nat, A, i), False{} <> t),
    and_mk(Bool.and(Nat.is_le(s, s), Nat.is_le(s, i)), WfN(G, i, n), and_mk(Nat.is_le(s, s), Nat.is_le(s, i), le_refl(s), hs),
      wn_to_wfn(G, i, n, Equal.cong(TW, Bool, x => twa(x), TW{WN(G, 1n+i, n), Un(G, A, n, 1n+i)}, TW{True{}, um(List.drop(&2, Nat, A, 1n+i), t)}, h))),
    Equal.trans(List<&2, Nat>, List.append(&2, Nat, slice(A, s, s), Un(G, A, n, i)), Un(G, A, n, i), um(List.drop(&2, Nat, A, i), False{} <> t),
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, z, Un(G, A, n, i)), slice(A, s, s), Nil{}, sl_self(A, s)),
      un_f(G, A, n, i, t, lnA, hlt, h)))

def tw_tr(-a: Bool, -b: List<&2, Nat>, -c: List<&2, Nat>, -d: List<&2, Nat>, h: {TW{a, b} == TW{True{}, c} : TW}, e: {c == d : List<&2, Nat>}) -> {TW{a, b} == TW{True{}, d} : TW}:
  %e : {TW{a, b} == TW{True{}, _} : TW}
  h

def um_back(+A: List<&2, Nat>, +i: Nat, +t: List<&2, Bool>, +lt: {Nat.is_lt(i, List.length(&2, Nat, A)) == True{} : Bool}) -> {um(List.drop(&2, Nat, A, Nat.add(i, 1n)), t) == um(List.drop(&2, Nat, A, i), True{} <> t) : List<&2, Nat>}:
  Equal.trans(List<&2, Nat>, um(List.drop(&2, Nat, A, Nat.add(i, 1n)), t), um(List.drop(&2, Nat, A, 1n+i), t), um(List.drop(&2, Nat, A, i), True{} <> t),
    Equal.cong(Nat, List<&2, Nat>, z => um(List.drop(&2, Nat, A, z), t), Nat.add(i, 1n), 1n+i, add1(i)),
    sy(List<&2, Nat>, um(List.drop(&2, Nat, A, i), True{} <> t), um(List.drop(&2, Nat, A, 1n+i), t), um_t(A, i, t, lt)))

def gen_nt(+i: Nat, +s: Nat, +A: List<&2, Nat>, +n: Nat, +e: {i == n : Nat}, +hs: {Nat.is_le(s, i) == True{} : Bool}) -> GS(True{}, Nil{}, i, s, A, n):
  tw_mk(WN(Xd.Grp{s, i} <> Nil{}, s, n), List.append(&2, Nat, slice(A, s, s), slice(A, i, n)), um(List.drop(&2, Nat, A, i), Nil{}),
    and_mk(Bool.and(Nat.is_le(s, s), Nat.is_le(s, i)), Nat.is_le(i, n), and_mk(Nat.is_le(s, s), Nat.is_le(s, i), le_refl(s), hs), eq_le(i, n, e)),
    Equal.trans(List<&2, Nat>, List.append(&2, Nat, slice(A, s, s), slice(A, i, n)), slice(A, i, n), um(List.drop(&2, Nat, A, i), Nil{}),
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, z, slice(A, i, n)), slice(A, s, s), Nil{}, sl_self(A, s)),
      Equal.trans(List<&2, Nat>, slice(A, i, n), Nil{}, um(List.drop(&2, Nat, A, i), Nil{}), merge_nil(A, i, n, e), sy(List<&2, Nat>, um(List.drop(&2, Nat, A, i), Nil{}), Nil{}, um_nil(List.drop(&2, Nat, A, i))))))

def gen_nf(+i: Nat, +A: List<&2, Nat>, +n: Nat, +e: {i == n : Nat}) -> GS(False{}, Nil{}, i, 0n, A, n):
  tw_mk(Nat.is_le(i, n), slice(A, i, n), um(List.drop(&2, Nat, A, i), Nil{}), eq_le(i, n, e),
    Equal.trans(List<&2, Nat>, slice(A, i, n), Nil{}, um(List.drop(&2, Nat, A, i), Nil{}), merge_nil(A, i, n, e), sy(List<&2, Nat>, um(List.drop(&2, Nat, A, i), Nil{}), Nil{}, um_nil(List.drop(&2, Nat, A, i)))))

def gs_ok(mask: List<&2, Bool>, +i: Nat, +s: Nat, inside: Bool, +A: List<&2, Nat>, +n: Nat, +hn: {Nat.add(i, List.length(&2, Bool, mask)) == n : Nat}, +hs: {imp(inside, Nat.is_le(s, i)) == True{} : Bool}, +lnA: {List.length(&2, Nat, A) == n : Nat}) ->
  GS(inside, mask, i, s, A, n):
  match mask inside:
    case Nil{} True{}:
      gen_nt(i, s, A, n, Equal.trans(Nat, i, Nat.add(i, 0n), n, sy(Nat, Nat.add(i, 0n), i, add_zero(i)), hn), hs)
    case Nil{} False{}:
      gen_nf(i, A, n, Equal.trans(Nat, i, Nat.add(i, 0n), n, sy(Nat, Nat.add(i, 0n), i, add_zero(i)), hn))
    case False{} <> +t False{}:
      case_ff(Gen(t, Nat.add(i, 1n), 0n, False{}), A, n, i, t, lnA, hlt_of(i, List.length(&2, Bool, t), n, A, hn, lnA),
        gs_cast(Gen(t, Nat.add(i, 1n), 0n, False{}), A, n, i, Nat.add(i, 1n), t, add1(i),
          gs_ok(t, Nat.add(i, 1n), 0n, False{}, A, n, Equal.trans(Nat, Nat.add(Nat.add(i, 1n), List.length(&2, Bool, t)), Nat.add(i, 1n+List.length(&2, Bool, t)), n, add_one_left(i, List.length(&2, Bool, t)), hn), {==}, lnA)))
    case False{} <> +t True{}:
      case_ft(Gen(t, Nat.add(i, 1n), 0n, False{}), s, A, n, i, t, lnA, hlt_of(i, List.length(&2, Bool, t), n, A, hn, lnA), hs,
        gs_cast(Gen(t, Nat.add(i, 1n), 0n, False{}), A, n, i, Nat.add(i, 1n), t, add1(i),
          gs_ok(t, Nat.add(i, 1n), 0n, False{}, A, n, Equal.trans(Nat, Nat.add(Nat.add(i, 1n), List.length(&2, Bool, t)), Nat.add(i, 1n+List.length(&2, Bool, t)), n, add_one_left(i, List.length(&2, Bool, t)), hn), {==}, lnA)))
    case True{} <> +t False{}:
      tw_tr(WN(Gen(t, Nat.add(i, 1n), i, True{}), i, n), Un(Gen(t, Nat.add(i, 1n), i, True{}), A, n, i), um(List.drop(&2, Nat, A, Nat.add(i, 1n)), t), um(List.drop(&2, Nat, A, i), True{} <> t),
        gs_ok(t, Nat.add(i, 1n), i, True{}, A, n, Equal.trans(Nat, Nat.add(Nat.add(i, 1n), List.length(&2, Bool, t)), Nat.add(i, 1n+List.length(&2, Bool, t)), n, add_one_left(i, List.length(&2, Bool, t)), hn), le_add_r(i, 1n), lnA),
        um_back(A, i, t, hlt_of(i, List.length(&2, Bool, t), n, A, hn, lnA)))
    case True{} <> +t True{}:
      tw_tr(WN(Gen(t, Nat.add(i, 1n), s, True{}), s, n), Un(Gen(t, Nat.add(i, 1n), s, True{}), A, n, s), um(List.drop(&2, Nat, A, Nat.add(i, 1n)), t), um(List.drop(&2, Nat, A, i), True{} <> t),
        gs_ok(t, Nat.add(i, 1n), s, True{}, A, n, Equal.trans(Nat, Nat.add(Nat.add(i, 1n), List.length(&2, Bool, t)), Nat.add(i, 1n+List.length(&2, Bool, t)), n, add_one_left(i, List.length(&2, Bool, t)), hn), le_trans(s, i, Nat.add(i, 1n), hs, le_add_r(i, 1n)), lnA),
        um_back(A, i, t, hlt_of(i, List.length(&2, Bool, t), n, A, hn, lnA)))

def first_ok(gs: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, -U0: List<&2, Nat>, +h: {TW{WN(gs, 0n, n), Un(gs, A, n, 0n)} == TW{True{}, U0} : TW}) -> CpJ(Xd.compact.first(gs), A, n, U0):
  match gs:
    case Nil{}:
      tw_mk(True{}, slice(A, 0n, n), U0, {==}, Equal.cong(TW, List<&2, Nat>, x => twb(x), TW{Nat.is_le(0n, n), slice(A, 0n, n)}, TW{True{}, U0}, h))
    case Xd.Grp{+s, +e} <> +t:
      +a = {Equal.cong(TW, Bool, x => twa(x), TW{WN(Xd.Grp{s, e} <> t, 0n, n), Un(Xd.Grp{s, e} <> t, A, n, 0n)}, TW{True{}, U0}, h) : {Bool.and(Bool.and(Nat.is_le(0n, s), Nat.is_le(s, e)), WfN(t, e, n)) == True{} : Bool}}
      +v = {Equal.cong(TW, List<&2, Nat>, x => twb(x), TW{WN(Xd.Grp{s, e} <> t, 0n, n), Un(Xd.Grp{s, e} <> t, A, n, 0n)}, TW{True{}, U0}, h) : {List.append(&2, Nat, slice(A, 0n, s), Un(t, A, n, e)) == U0 : List<&2, Nat>}}
      j_mk(Nil{}, t, A, n, s, e, U0,
        and_mk(Bool.and(True{}, Nat.is_le(s, e)), WfN(t, e, n), and_r(Nat.is_le(0n, s), Nat.is_le(s, e), and_l(Bool.and(Nat.is_le(0n, s), Nat.is_le(s, e)), WfN(t, e, n), a)), and_r(Bool.and(Nat.is_le(0n, s), Nat.is_le(s, e)), WfN(t, e, n), a)),
        v)

def um_tl(L: List<&2, Nat>) -> List<&2, Nat>:
  match L:
    case Nil{}:
      Nil{}
    case _ <> t:
      t

def urf_step(+p: Nat, L: List<&2, Nat>, +acc: List<&2, Bool>, ih: {um(um_tl(L), Xd.repeat(p, False{}, acc)) == List.append(&2, Nat, List.take(&2, Nat, um_tl(L), p), um(List.drop(&2, Nat, um_tl(L), p), acc)) : List<&2, Nat>}) ->
  {um(L, False{} <> Xd.repeat(p, False{}, acc)) == List.append(&2, Nat, List.take(&2, Nat, L, 1n+p), um(List.drop(&2, Nat, L, 1n+p), acc)) : List<&2, Nat>}:
  match L:
    case Nil{}:
      {==}
    case x <> t:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => x <> z, um(t, Xd.repeat(p, False{}, acc)), List.append(&2, Nat, List.take(&2, Nat, t, p), um(List.drop(&2, Nat, t, p), acc)), ih)

def urt_step(+p: Nat, L: List<&2, Nat>, +acc: List<&2, Bool>, ih: {um(um_tl(L), Xd.repeat(p, True{}, acc)) == um(List.drop(&2, Nat, um_tl(L), p), acc) : List<&2, Nat>}) ->
  {um(L, True{} <> Xd.repeat(p, True{}, acc)) == um(List.drop(&2, Nat, L, 1n+p), acc) : List<&2, Nat>}:
  match L:
    case Nil{}:
      {==}
    case _ <> t:
      ih

def um_rep_f(+c: Nat, +L: List<&2, Nat>, +acc: List<&2, Bool>) -> {um(L, Xd.repeat(c, False{}, acc)) == List.append(&2, Nat, List.take(&2, Nat, L, c), um(List.drop(&2, Nat, L, c), acc)) : List<&2, Nat>}:
  match c:
    case 0n:
      %sy(List<&2, Nat>, List.take(&2, Nat, L, 0n), Nil{}, take0(L)) : {um(L, acc) == List.append(&2, Nat, _, um(List.drop(&2, Nat, L, 0n), acc)) : List<&2, Nat>}
      %sy(List<&2, Nat>, List.drop(&2, Nat, L, 0n), L, drop0(L)) : {um(L, acc) == List.append(&2, Nat, Nil{}, um(_, acc)) : List<&2, Nat>}
      {==}
    case 1n+p:
      %sy(List<&2, Bool>, Xd.repeat(p, False{}, False{} <> acc), False{} <> Xd.repeat(p, False{}, acc), rep_cons(p, False{}, acc)) : {um(L, _) == List.append(&2, Nat, List.take(&2, Nat, L, 1n+p), um(List.drop(&2, Nat, L, 1n+p), acc)) : List<&2, Nat>}
      urf_step(p, L, acc, um_rep_f(p, um_tl(L), acc))

def um_rep_t(+c: Nat, +L: List<&2, Nat>, +acc: List<&2, Bool>) -> {um(L, Xd.repeat(c, True{}, acc)) == um(List.drop(&2, Nat, L, c), acc) : List<&2, Nat>}:
  match c:
    case 0n:
      %sy(List<&2, Nat>, List.drop(&2, Nat, L, 0n), L, drop0(L)) : {um(L, acc) == um(_, acc) : List<&2, Nat>}
      {==}
    case 1n+p:
      %sy(List<&2, Bool>, Xd.repeat(p, True{}, True{} <> acc), True{} <> Xd.repeat(p, True{}, acc), rep_cons(p, True{}, acc)) : {um(L, _) == um(List.drop(&2, Nat, L, 1n+p), acc) : List<&2, Nat>}
      urt_step(p, L, acc, um_rep_t(p, um_tl(L), acc))

def drop_to(+A: List<&2, Nat>, +s: Nat, +e: Nat, +h: {Nat.is_le(s, e) == True{} : Bool}) -> {List.drop(&2, Nat, List.drop(&2, Nat, A, s), Nat.sub(e, s)) == List.drop(&2, Nat, A, e) : List<&2, Nat>}:
  Equal.trans(List<&2, Nat>, List.drop(&2, Nat, List.drop(&2, Nat, A, s), Nat.sub(e, s)), List.drop(&2, Nat, A, Nat.add(s, Nat.sub(e, s))), List.drop(&2, Nat, A, e),
    drop_drop(A, s, Nat.sub(e, s)),
    Equal.cong(Nat, List<&2, Nat>, z => List.drop(&2, Nat, A, z), Nat.add(s, Nat.sub(e, s)), e, add_sub(s, e, h)))

def um_X(+A: List<&2, Nat>, +s: Nat, +e: Nat, +at: Nat, +acc: List<&2, Bool>, +hse: {Nat.is_le(s, e) == True{} : Bool}, +hea: {Nat.is_le(e, at) == True{} : Bool}) ->
  {um(List.drop(&2, Nat, A, s), Xd.repeat(Nat.sub(e, s), True{}, Xd.repeat(Nat.sub(at, e), False{}, acc))) == List.append(&2, Nat, slice(A, e, at), um(List.drop(&2, Nat, A, at), acc)) : List<&2, Nat>}:
  +D = List.drop(&2, Nat, A, s)
  +Y = Xd.repeat(Nat.sub(at, e), False{}, acc)
  Equal.trans(List<&2, Nat>, um(D, Xd.repeat(Nat.sub(e, s), True{}, Y)), um(List.drop(&2, Nat, D, Nat.sub(e, s)), Y), List.append(&2, Nat, slice(A, e, at), um(List.drop(&2, Nat, A, at), acc)),
    um_rep_t(Nat.sub(e, s), D, Y),
    Equal.trans(List<&2, Nat>, um(List.drop(&2, Nat, D, Nat.sub(e, s)), Y), um(List.drop(&2, Nat, A, e), Y), List.append(&2, Nat, slice(A, e, at), um(List.drop(&2, Nat, A, at), acc)),
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => um(z, Y), List.drop(&2, Nat, D, Nat.sub(e, s)), List.drop(&2, Nat, A, e), drop_to(A, s, e, hse)),
      Equal.trans(List<&2, Nat>, um(List.drop(&2, Nat, A, e), Y), List.append(&2, Nat, slice(A, e, at), um(List.drop(&2, Nat, List.drop(&2, Nat, A, e), Nat.sub(at, e)), acc)), List.append(&2, Nat, slice(A, e, at), um(List.drop(&2, Nat, A, at), acc)),
        um_rep_f(Nat.sub(at, e), List.drop(&2, Nat, A, e), acc),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, slice(A, e, at), um(z, acc)), List.drop(&2, Nat, List.drop(&2, Nat, A, e), Nat.sub(at, e)), List.drop(&2, Nat, A, at), drop_to(A, e, at, hea)))))

def um_mask(G: List<&2, Xd.Grp>, +at: Nat, +acc: List<&2, Bool>, +A: List<&2, Nat>, +wf: {WfP(G, 1n+at) == True{} : Bool}) ->
  {um(A, Xd.mask_of(G, at, acc)) == List.append(&2, Nat, Up(G, A, at), um(List.drop(&2, Nat, A, at), acc)) : List<&2, Nat>}:
  match G:
    case Nil{}:
      %sy(List<&2, Nat>, List.drop(&2, Nat, A, 0n), A, drop0(A)) : {um(A, Xd.repeat(at, False{}, acc)) == List.append(&2, Nat, List.take(&2, Nat, _, Nat.sub(at, 0n)), um(List.drop(&2, Nat, A, at), acc)) : List<&2, Nat>}
      %sy(Nat, Nat.sub(at, 0n), at, sub_zero(at)) : {um(A, Xd.repeat(at, False{}, acc)) == List.append(&2, Nat, List.take(&2, Nat, A, _), um(List.drop(&2, Nat, A, at), acc)) : List<&2, Nat>}
      um_rep_f(at, A, acc)
    case Xd.Grp{+s, +e} <> +t:
      +x = {and_l(Bool.and(Nat.is_le(s, e), Nat.is_lt(e, 1n+at)), WfP(t, s), wf) : {Bool.and(Nat.is_le(s, e), Nat.is_lt(e, 1n+at)) == True{} : Bool}}
      +hse = {and_l(Nat.is_le(s, e), Nat.is_lt(e, 1n+at), x) : {Nat.is_le(s, e) == True{} : Bool}}
      +hea = {le_of_lt(e, 1n+at, and_r(Nat.is_le(s, e), Nat.is_lt(e, 1n+at), x)) : {Nat.is_le(e, at) == True{} : Bool}}
      +rest = {and_r(Bool.and(Nat.is_le(s, e), Nat.is_lt(e, 1n+at)), WfP(t, s), wf) : {WfP(t, s) == True{} : Bool}}
      +X = Xd.repeat(Nat.sub(e, s), True{}, Xd.repeat(Nat.sub(at, e), False{}, acc))
      Equal.trans(List<&2, Nat>, um(A, Xd.mask_of(t, s, X)), List.append(&2, Nat, Up(t, A, s), um(List.drop(&2, Nat, A, s), X)), List.append(&2, Nat, List.append(&2, Nat, Up(t, A, s), slice(A, e, at)), um(List.drop(&2, Nat, A, at), acc)),
        um_mask(t, s, X, A, wfp_mono(t, s, 1n+s, le_succ(s), rest)),
        Equal.trans(List<&2, Nat>, List.append(&2, Nat, Up(t, A, s), um(List.drop(&2, Nat, A, s), X)), List.append(&2, Nat, Up(t, A, s), List.append(&2, Nat, slice(A, e, at), um(List.drop(&2, Nat, A, at), acc))), List.append(&2, Nat, List.append(&2, Nat, Up(t, A, s), slice(A, e, at)), um(List.drop(&2, Nat, A, at), acc)),
          Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, Up(t, A, s), z), um(List.drop(&2, Nat, A, s), X), List.append(&2, Nat, slice(A, e, at), um(List.drop(&2, Nat, A, at), acc)), um_X(A, s, e, at, acc, hse, hea)),
          sy(List<&2, Nat>, List.append(&2, Nat, List.append(&2, Nat, Up(t, A, s), slice(A, e, at)), um(List.drop(&2, Nat, A, at), acc)), List.append(&2, Nat, Up(t, A, s), List.append(&2, Nat, slice(A, e, at), um(List.drop(&2, Nat, A, at), acc))), app_assocN(Up(t, A, s), slice(A, e, at), um(List.drop(&2, Nat, A, at), acc)))))

def a4(+s: Nat, +e: Nat, +at: Nat, +L: Nat, +hse: {Nat.is_le(s, e) == True{} : Bool}, +hea: {Nat.is_le(e, at) == True{} : Bool}) ->
  {Nat.add(s, Nat.add(Nat.sub(e, s), Nat.add(Nat.sub(at, e), L))) == Nat.add(at, L) : Nat}:
  +Z = Nat.add(Nat.sub(at, e), L)
  Equal.trans(Nat, Nat.add(s, Nat.add(Nat.sub(e, s), Z)), Nat.add(Nat.add(s, Nat.sub(e, s)), Z), Nat.add(at, L),
    sy(Nat, Nat.add(Nat.add(s, Nat.sub(e, s)), Z), Nat.add(s, Nat.add(Nat.sub(e, s), Z)), add_assoc(s, Nat.sub(e, s), Z)),
    Equal.trans(Nat, Nat.add(Nat.add(s, Nat.sub(e, s)), Z), Nat.add(e, Z), Nat.add(at, L),
      Equal.cong(Nat, Nat, x => Nat.add(x, Z), Nat.add(s, Nat.sub(e, s)), e, add_sub(s, e, hse)),
      Equal.trans(Nat, Nat.add(e, Z), Nat.add(Nat.add(e, Nat.sub(at, e)), L), Nat.add(at, L),
        sy(Nat, Nat.add(Nat.add(e, Nat.sub(at, e)), L), Nat.add(e, Z), add_assoc(e, Nat.sub(at, e), L)),
        Equal.cong(Nat, Nat, x => Nat.add(x, L), Nat.add(e, Nat.sub(at, e)), at, add_sub(e, at, hea)))))

def len_mask(G: List<&2, Xd.Grp>, +at: Nat, +acc: List<&2, Bool>, +wf: {WfP(G, 1n+at) == True{} : Bool}) -> {List.length(&2, Bool, Xd.mask_of(G, at, acc)) == Nat.add(at, List.length(&2, Bool, acc)) : Nat}:
  match G:
    case Nil{}:
      lenb_rep(at, False{}, acc)
    case Xd.Grp{+s, +e} <> +t:
      +x = {and_l(Bool.and(Nat.is_le(s, e), Nat.is_lt(e, 1n+at)), WfP(t, s), wf) : {Bool.and(Nat.is_le(s, e), Nat.is_lt(e, 1n+at)) == True{} : Bool}}
      +hse = {and_l(Nat.is_le(s, e), Nat.is_lt(e, 1n+at), x) : {Nat.is_le(s, e) == True{} : Bool}}
      +hea = {le_of_lt(e, 1n+at, and_r(Nat.is_le(s, e), Nat.is_lt(e, 1n+at), x)) : {Nat.is_le(e, at) == True{} : Bool}}
      +rest = {and_r(Bool.and(Nat.is_le(s, e), Nat.is_lt(e, 1n+at)), WfP(t, s), wf) : {WfP(t, s) == True{} : Bool}}
      +Y = Xd.repeat(Nat.sub(at, e), False{}, acc)
      +X = Xd.repeat(Nat.sub(e, s), True{}, Y)
      Equal.trans(Nat, List.length(&2, Bool, Xd.mask_of(t, s, X)), Nat.add(s, List.length(&2, Bool, X)), Nat.add(at, List.length(&2, Bool, acc)),
        len_mask(t, s, X, wfp_mono(t, s, 1n+s, le_succ(s), rest)),
        Equal.trans(Nat, Nat.add(s, List.length(&2, Bool, X)), Nat.add(s, Nat.add(Nat.sub(e, s), Nat.add(Nat.sub(at, e), List.length(&2, Bool, acc)))), Nat.add(at, List.length(&2, Bool, acc)),
          Equal.cong(Nat, Nat, z => Nat.add(s, z), List.length(&2, Bool, X), Nat.add(Nat.sub(e, s), Nat.add(Nat.sub(at, e), List.length(&2, Bool, acc))),
            Equal.trans(Nat, List.length(&2, Bool, X), Nat.add(Nat.sub(e, s), List.length(&2, Bool, Y)), Nat.add(Nat.sub(e, s), Nat.add(Nat.sub(at, e), List.length(&2, Bool, acc))),
              lenb_rep(Nat.sub(e, s), True{}, Y),
              Equal.cong(Nat, Nat, z => Nat.add(Nat.sub(e, s), z), List.length(&2, Bool, Y), Nat.add(Nat.sub(at, e), List.length(&2, Bool, acc)), lenb_rep(Nat.sub(at, e), False{}, acc)))),
          a4(s, e, at, List.length(&2, Bool, acc), hse, hea)))

def mask_final(+G: List<&2, Xd.Grp>, +A: List<&2, Nat>, +n: Nat, -U0: List<&2, Nat>, +gj: GJ(G, A, n, U0)) -> {List.length(&2, Bool, Xd.mask_of(G, n, Nil{})) == n : Nat} & {um(A, Xd.mask_of(G, n, Nil{})) == U0 : List<&2, Nat>}:
  +wf = {Equal.cong(TW, Bool, x => twa(x), TW{WfP(G, 1n+n), Up(G, A, n)}, TW{True{}, U0}, gj) : {WfP(G, 1n+n) == True{} : Bool}}
  +up = {Equal.cong(TW, List<&2, Nat>, x => twb(x), TW{WfP(G, 1n+n), Up(G, A, n)}, TW{True{}, U0}, gj) : {Up(G, A, n) == U0 : List<&2, Nat>}}
  (Equal.trans(Nat, List.length(&2, Bool, Xd.mask_of(G, n, Nil{})), Nat.add(n, 0n), n, len_mask(G, n, Nil{}, wf), add_zero(n)),
    Equal.trans(List<&2, Nat>, um(A, Xd.mask_of(G, n, Nil{})), List.append(&2, Nat, Up(G, A, n), um(List.drop(&2, Nat, A, n), Nil{})), U0,
      um_mask(G, n, Nil{}, A, wf),
      Equal.trans(List<&2, Nat>, List.append(&2, Nat, Up(G, A, n), um(List.drop(&2, Nat, A, n), Nil{})), List.append(&2, Nat, Up(G, A, n), Nil{}), U0,
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, Up(G, A, n), z), um(List.drop(&2, Nat, A, n), Nil{}), Nil{}, um_nil(List.drop(&2, Nat, A, n))),
        Equal.trans(List<&2, Nat>, List.append(&2, Nat, Up(G, A, n), Nil{}), Up(G, A, n), U0, app_nil(&2, Nat, Up(G, A, n)), up))))

def cr_ok(ta: Xd.Tab, ti: Xd.Tab, tg: Xd.Tab, +ind: Bool, +n: Nat, +gs: List<&2, Xd.Grp>, +A: List<&2, Nat>, -P: List<&2, Nat>, +tw: TabW(ta, A, n, P), -U0: List<&2, Nat>, +h: {TW{WN(gs, 0n, n), Un(gs, A, n, 0n)} == TW{True{}, U0} : TW}) ->
  {List.length(&2, Bool, Xd.compact.run(ind, ta, ti, tg, n, gs)) == n : Nat} & {um(A, Xd.compact.run(ind, ta, ti, tg, n, gs)) == U0 : List<&2, Nat>}:
  match ta ti tg:
    case Xd.Tab{+t1, +h1} Xd.Tab{+t2, +h2} Xd.Tab{+t3, +h3}:
      mask_final(Xd.cp(Nat.add(n, 2n), ind, t1, h1, t2, h2, t3, h3, n, Xd.compact.first(gs)), A, n, U0,
        cp_ok(Nat.add(n, 2n), Xd.compact.first(gs), ind, t1, h1, t2, h2, t3, h3, n, A, P, tw, U0, first_ok(gs, A, n, U0, h)))

def ch_len(+m: List<&2, Bool>, +A: List<&2, Nat>, h: {List.length(&2, Bool, m) == List.length(&2, Nat, A) : Nat}) -> {Nat.add(List.length(&2, Nat, um(A, m)), Spec.changed(m)) == List.length(&2, Nat, A) : Nat}:
  match m A:
    case Nil{} Nil{}:
      {==}
    case Nil{} _ <> u:
      absurd({Nat.add(List.length(&2, Nat, um(A, Nil{})), Spec.changed(Nil{})) == List.length(&2, Nat, A) : Nat}, zn_empty(List.length(&2, Nat, u), h))
    case _ <> t Nil{}:
      absurd({Nat.add(List.length(&2, Nat, um(Nil{}, m)), Spec.changed(m)) == List.length(&2, Nat, Nil{}) : Nat}, nz_empty(List.length(&2, Bool, t), h))
    case True{} <> +t _ <> +u:
      Equal.trans(Nat, Nat.add(List.length(&2, Nat, um(u, t)), 1n+Spec.changed(t)), 1n+Nat.add(List.length(&2, Nat, um(u, t)), Spec.changed(t)), 1n+List.length(&2, Nat, u), add_succ(List.length(&2, Nat, um(u, t)), Spec.changed(t)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(List.length(&2, Nat, um(u, t)), Spec.changed(t)), List.length(&2, Nat, u), ch_len(t, u, succ_inj(List.length(&2, Bool, t), List.length(&2, Nat, u), h))))
    case False{} <> +t _ <> +u:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(List.length(&2, Nat, um(u, t)), Spec.changed(t)), List.length(&2, Nat, u), ch_len(t, u, succ_inj(List.length(&2, Bool, t), List.length(&2, Nat, u), h)))

def sub_of_add(+X: Nat, +c: Nat) -> {Nat.sub(Nat.add(X, c), X) == c : Nat}:
  match X:
    case 0n:
      sub_zero(c)
    case 1n+p:
      sub_of_add(p, c)

def ch_eq(+m1: List<&2, Bool>, +m2: List<&2, Bool>, +A: List<&2, Nat>, h1: {List.length(&2, Bool, m1) == List.length(&2, Nat, A) : Nat}, h2: {List.length(&2, Bool, m2) == List.length(&2, Nat, A) : Nat}, e: {um(A, m1) == um(A, m2) : List<&2, Nat>}) -> {Spec.changed(m1) == Spec.changed(m2) : Nat}:
  +X1 = List.length(&2, Nat, um(A, m1))
  +X2 = List.length(&2, Nat, um(A, m2))
  +ex = {Equal.cong(List<&2, Nat>, Nat, z => List.length(&2, Nat, z), um(A, m1), um(A, m2), e) : {X1 == X2 : Nat}}
  Equal.trans(Nat, Spec.changed(m1), Nat.sub(List.length(&2, Nat, A), X1), Spec.changed(m2),
    Equal.trans(Nat, Spec.changed(m1), Nat.sub(Nat.add(X1, Spec.changed(m1)), X1), Nat.sub(List.length(&2, Nat, A), X1),
      sy(Nat, Nat.sub(Nat.add(X1, Spec.changed(m1)), X1), Spec.changed(m1), sub_of_add(X1, Spec.changed(m1))),
      Equal.cong(Nat, Nat, z => Nat.sub(z, X1), Nat.add(X1, Spec.changed(m1)), List.length(&2, Nat, A), ch_len(m1, A, h1))),
    Equal.trans(Nat, Nat.sub(List.length(&2, Nat, A), X1), Nat.sub(List.length(&2, Nat, A), X2), Spec.changed(m2),
      Equal.cong(Nat, Nat, z => Nat.sub(List.length(&2, Nat, A), z), X1, X2, ex),
      Equal.trans(Nat, Nat.sub(List.length(&2, Nat, A), X2), Nat.sub(Nat.add(X2, Spec.changed(m2)), X2), Spec.changed(m2),
        Equal.cong(Nat, Nat, z => Nat.sub(z, X2), List.length(&2, Nat, A), Nat.add(X2, Spec.changed(m2)), sy(Nat, Nat.add(X2, Spec.changed(m2)), List.length(&2, Nat, A), ch_len(m2, A, h2))),
        sub_of_add(X2, Spec.changed(m2)))))

def gs_init(+ma: List<&2, Bool>, +A: List<&2, Nat>, +n: Nat, +e1: {List.length(&2, Bool, ma) == n : Nat}, +lna: {List.length(&2, Nat, A) == n : Nat}) ->
  {TW{WN(Xd.groups(ma, 0n, 0n, False{}, Nil{}), 0n, n), Un(Xd.groups(ma, 0n, 0n, False{}, Nil{}), A, n, 0n)} == TW{True{}, um(A, ma)} : TW}:
  %sy(List<&2, Xd.Grp>, Xd.groups(ma, 0n, 0n, False{}, Nil{}), Gen(ma, 0n, 0n, False{}), groups_eq(ma, 0n, 0n, False{}, Nil{})) : {TW{WN(_, 0n, n), Un(_, A, n, 0n)} == TW{True{}, um(A, ma)} : TW}
  tw_tr(WN(Gen(ma, 0n, 0n, False{}), 0n, n), Un(Gen(ma, 0n, 0n, False{}), A, n, 0n), um(List.drop(&2, Nat, A, 0n), ma), um(A, ma),
    gs_ok(ma, 0n, 0n, False{}, A, n, e1, {==}, lna),
    Equal.cong(List<&2, Nat>, List<&2, Nat>, z => um(z, ma), List.drop(&2, Nat, A, 0n), A, drop0(A)))

def cp_fin(+M: List<&2, Bool>, +mb: List<&2, Bool>, +ma: List<&2, Bool>, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +lm: {List.length(&2, Bool, M) == List.length(&2, Xd.Rec, a) : Nat}, +eum: {um(Xd.rec_ids(a), M) == um(Xd.rec_ids(a), ma) : List<&2, Nat>}, +e1: {List.length(&2, Bool, ma) == List.length(&2, Xd.Rec, a) : Nat}, +e2: {List.length(&2, Bool, mb) == List.length(&2, Xd.Rec, b) : Nat}, +e3: {um(Xd.rec_ids(a), ma) == um(Xd.rec_ids(b), mb) : List<&2, Nat>}) ->
  {Spec.marks_ok(Xd.Marks{M, mb}, a, b) == True{} : Bool} & {Spec.changed(M) == Spec.changed(ma) : Nat}:
  +la = {sy(Nat, List.length(&2, Nat, Xd.rec_ids(a)), List.length(&2, Xd.Rec, a), rec_len(a)) : {List.length(&2, Xd.Rec, a) == List.length(&2, Nat, Xd.rec_ids(a)) : Nat}}
  +lb = {sy(Nat, List.length(&2, Nat, Xd.rec_ids(b)), List.length(&2, Xd.Rec, b), rec_len(b)) : {List.length(&2, Xd.Rec, b) == List.length(&2, Nat, Xd.rec_ids(b)) : Nat}}
  (final_go(M, mb, a, b, Equal.trans(Nat, List.length(&2, Bool, M), List.length(&2, Xd.Rec, a), List.length(&2, Nat, Xd.rec_ids(a)), lm, la), Equal.trans(Nat, List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b), List.length(&2, Nat, Xd.rec_ids(b)), e2, lb), Equal.trans(List<&2, Nat>, um(Xd.rec_ids(a), M), um(Xd.rec_ids(a), ma), um(Xd.rec_ids(b), mb), eum, e3)),
    ch_eq(M, ma, Xd.rec_ids(a), Equal.trans(Nat, List.length(&2, Bool, M), List.length(&2, Xd.Rec, a), List.length(&2, Nat, Xd.rec_ids(a)), lm, la), Equal.trans(Nat, List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a), List.length(&2, Nat, Xd.rec_ids(a)), e1, la), eum))

def cp_pair(+M: List<&2, Bool>, +mb: List<&2, Bool>, +ma: List<&2, Bool>, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +e1: {List.length(&2, Bool, ma) == List.length(&2, Xd.Rec, a) : Nat}, +e2: {List.length(&2, Bool, mb) == List.length(&2, Xd.Rec, b) : Nat}, +e3: {um(Xd.rec_ids(a), ma) == um(Xd.rec_ids(b), mb) : List<&2, Nat>},
  p: {List.length(&2, Bool, M) == List.length(&2, Xd.Rec, a) : Nat} & {um(Xd.rec_ids(a), M) == um(Xd.rec_ids(a), ma) : List<&2, Nat>}) ->
  {Spec.marks_ok(Xd.Marks{M, mb}, a, b) == True{} : Bool} & {Spec.changed(M) == Spec.changed(ma) : Nat}:
  match p:
    case (lm, eum):
      cp_fin(M, mb, ma, a, b, lm, eum, e1, e2, e3)

def valid_e1(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +valid: {Spec.marks_ok(Xd.Marks{ma, mb}, a, b) == True{} : Bool}) -> {List.length(&2, Bool, ma) == List.length(&2, Xd.Rec, a) : Nat}:
  +c1 = Nat.is_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a))
  +c2 = Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b))
  +c3 = Spec.same_ids(Spec.unmarked(a, ma), Spec.unmarked(b, mb))
  nat_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a), and_l(c1, c2, and_l(Bool.and(c1, c2), c3, valid)))

def valid_e2(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +valid: {Spec.marks_ok(Xd.Marks{ma, mb}, a, b) == True{} : Bool}) -> {List.length(&2, Bool, mb) == List.length(&2, Xd.Rec, b) : Nat}:
  +c1 = Nat.is_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a))
  +c2 = Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b))
  +c3 = Spec.same_ids(Spec.unmarked(a, ma), Spec.unmarked(b, mb))
  nat_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b), and_r(c1, c2, and_l(Bool.and(c1, c2), c3, valid)))

def valid_e3(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +valid: {Spec.marks_ok(Xd.Marks{ma, mb}, a, b) == True{} : Bool}) -> {Spec.unmarked(a, ma) == Spec.unmarked(b, mb) : List<&2, Nat>}:
  +c1 = Nat.is_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a))
  +c2 = Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b))
  +c3 = Spec.same_ids(Spec.unmarked(a, ma), Spec.unmarked(b, mb))
  same_eq(Spec.unmarked(a, ma), Spec.unmarked(b, mb), and_r(Bool.and(c1, c2), c3, valid))

def cp_go(+ind: Bool, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +ma: List<&2, Bool>, +mb: List<&2, Bool>, +valid: {Spec.marks_ok(Xd.Marks{ma, mb}, a, b) == True{} : Bool}) ->
  {Spec.marks_ok(Xd.Marks{Xd.compact(ind, a, b, ma, mb), mb}, a, b) == True{} : Bool} & {Spec.changed(Xd.compact(ind, a, b, ma, mb)) == Spec.changed(ma) : Nat}:
  +A = Xd.rec_ids(a)
  +n = List.length(&2, Xd.Rec, a)
  +ob = Xd.bounds(mb, False{}, Nil{})
  +gs = Xd.groups(ma, 0n, 0n, False{}, Nil{})
  +e1 = valid_e1(ma, mb, a, b, valid)
  +e2 = valid_e2(ma, mb, a, b, valid)
  +e3 = {Equal.trans(List<&2, Nat>, um(Xd.rec_ids(a), ma), Spec.unmarked(a, ma), um(Xd.rec_ids(b), mb), sy(List<&2, Nat>, Spec.unmarked(a, ma), um(Xd.rec_ids(a), ma), unm_rec(a, ma)), Equal.trans(List<&2, Nat>, Spec.unmarked(a, ma), Spec.unmarked(b, mb), um(Xd.rec_ids(b), mb), valid_e3(ma, mb, a, b, valid), unm_rec(b, mb))) : {um(Xd.rec_ids(a), ma) == um(Xd.rec_ids(b), mb) : List<&2, Nat>}}
  cp_pair(Xd.compact.run(ind, Xd.tab_make(A, n), Xd.tab_make(Xd.rec_inds(a), n), Xd.tab_make(ob, List.length(&2, Nat, ob)), n, gs), mb, ma, a, b, e1, e2, e3,
    cr_ok(Xd.tab_make(A, n), Xd.tab_make(Xd.rec_inds(a), n), Xd.tab_make(ob, List.length(&2, Nat, ob)), ind, n, gs, A, Pn(n), tab_ok(A, n, rec_len(a)), um(A, ma), gs_init(ma, A, n, e1, rec_len(a))))

def Laws.compact_preserves(ind, a, b, ma, mb, valid):
  cp_go(ind, a, b, ma, mb, valid)

# The whole pipeline
# ------------------

def cost_post(-H: List<&2, Xd.Hunk>, -g: Bool, -at1: Nat, -at2: Nat, -A: List<&2, Nat>, -B: List<&2, Nat>, -ma: List<&2, Bool>, -mb: List<&2, Bool>, -N1: Nat, -N2: Nat, p: Post(H, g, at1, at2, A, B, ma, mb, N1, N2)) -> {Spec.cost(H) == Nat.add(Spec.changed(ma), Spec.changed(mb)) : Nat}:
  match p:
    case (_, (_, (_, (_, c)))):
      c

def build_cost(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +valid: {Spec.marks_ok(Xd.Marks{ma, mb}, a, b) == True{} : Bool}) ->
  {Spec.cost(Xd.build_script(Xd.Marks{ma, mb})) == Nat.add(Spec.changed(ma), Spec.changed(mb)) : Nat}:
  +e1 = valid_e1(ma, mb, a, b, valid)
  +e2 = valid_e2(ma, mb, a, b, valid)
  +e3u = valid_e3(ma, mb, a, b, valid)
  +S = Nat.add(List.length(&2, Bool, ma), List.length(&2, Bool, mb))
  +F = Nat.mul(2n, Nat.add(S, 2n))
  %sy(List<&2, Xd.Hunk>, Xd.build_go(F, Xd.BGo{ma, mb, 0n, 0n}, Nil{}), gen(F, Xd.BGo{ma, mb, 0n, 0n}), gen_ok(F, Xd.BGo{ma, mb, 0n, 0n}, Nil{})) : {Spec.cost(_) == Nat.add(Spec.changed(ma), Spec.changed(mb)) : Nat}
  cost_post(gen(F, Xd.BGo{ma, mb, 0n, 0n}), True{}, 0n, 0n, Spec.ids(a), Spec.ids(b), ma, mb, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b),
    thm(F, ma, mb, Spec.ids(a), Spec.ids(b), 0n, 0n, True{}, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b),
      (Equal.trans(Nat, List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a), List.length(&2, Nat, Spec.ids(a)), e1, sy(Nat, List.length(&2, Nat, Spec.ids(a)), List.length(&2, Xd.Rec, a), ids_len(a))),
        (Equal.trans(Nat, List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b), List.length(&2, Nat, Spec.ids(b)), e2, sy(Nat, List.length(&2, Nat, Spec.ids(b)), List.length(&2, Xd.Rec, b), ids_len(b))),
          Equal.trans(List<&2, Nat>, um(Spec.ids(a), ma), Spec.unmarked(a, ma), um(Spec.ids(b), mb), sy(List<&2, Nat>, Spec.unmarked(a, ma), um(Spec.ids(a), ma), unm_ids(a, ma)),
            Equal.trans(List<&2, Nat>, Spec.unmarked(a, ma), Spec.unmarked(b, mb), um(Spec.ids(b), mb), e3u, unm_ids(b, mb))))),
      cast_to_mul(S), {==}, e1, e2))

def mo_sym(+ma: List<&2, Bool>, +mb: List<&2, Bool>, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +valid: {Spec.marks_ok(Xd.Marks{ma, mb}, a, b) == True{} : Bool}) -> {Spec.marks_ok(Xd.Marks{mb, ma}, b, a) == True{} : Bool}:
  and_mk(Bool.and(Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b)), Nat.is_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a))), Spec.same_ids(Spec.unmarked(b, mb), Spec.unmarked(a, ma)),
    and_mk(Nat.is_eq(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b)), Nat.is_eq(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a)), is_eq_e(List.length(&2, Bool, mb), List.length(&2, Xd.Rec, b), valid_e2(ma, mb, a, b, valid)), is_eq_e(List.length(&2, Bool, ma), List.length(&2, Xd.Rec, a), valid_e1(ma, mb, a, b, valid))),
    sids_eq(Spec.unmarked(b, mb), Spec.unmarked(a, ma), sy(List<&2, Nat>, Spec.unmarked(a, ma), Spec.unmarked(b, mb), valid_e3(ma, mb, a, b, valid))))

def ch(r: Xd.Run) -> Nat:
  match r:
    case Xd.Run{Xd.Marks{x, y}, _, _}:
      Nat.add(Spec.changed(x), Spec.changed(y))

def add_cong2(-a: Nat, -b: Nat, -c: Nat, -d: Nat, e1: {a == b : Nat}, e2: {c == d : Nat}) -> {Nat.add(a, c) == Nat.add(b, d) : Nat}:
  %e1 : {Nat.add(a, c) == Nat.add(_, d) : Nat}
  %e2 : {Nat.add(a, c) == Nat.add(a, _) : Nat}
  {==}

def v_first(-H: List<&2, Xd.Hunk>, -a: List<&2, Xd.Rec>, -b: List<&2, Xd.Rec>, -X: Type, p: Spec.Valid(H, a, b) & X) -> Spec.Valid(H, a, b):
  match p:
    case (v, _):
      v

def dfin4(+ind: Bool, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +ma: List<&2, Bool>, +mb: List<&2, Bool>, +m2: List<&2, Bool>, +c2: {Spec.changed(m2) == Spec.changed(ma) : Nat},
  +mok3: {Spec.marks_ok(Xd.Marks{Xd.compact(ind, b, a, mb, m2), m2}, b, a) == True{} : Bool}, +c3: {Spec.changed(Xd.compact(ind, b, a, mb, m2)) == Spec.changed(mb) : Nat}) ->
  Spec.Valid(Xd.build_script(Xd.Marks{m2, Xd.compact(ind, b, a, mb, m2)}), a, b) & {Spec.cost(Xd.build_script(Xd.Marks{m2, Xd.compact(ind, b, a, mb, m2)})) == Nat.add(Spec.changed(ma), Spec.changed(mb)) : Nat}:
  +M2 = Xd.compact(ind, b, a, mb, m2)
  +mok4 = {mo_sym(M2, m2, b, a, mok3) : {Spec.marks_ok(Xd.Marks{m2, M2}, a, b) == True{} : Bool}}
  (v_first(Xd.build_script(Xd.Marks{m2, M2}), a, b, {Spec.script_marks(Xd.build_script(Xd.Marks{m2, M2}), List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == Xd.Marks{m2, M2} : Xd.Marks}, fa(Xd.Marks{m2, M2}, a, b, mok4)),
    Equal.trans(Nat, Spec.cost(Xd.build_script(Xd.Marks{m2, M2})), Nat.add(Spec.changed(m2), Spec.changed(M2)), Nat.add(Spec.changed(ma), Spec.changed(mb)),
      build_cost(m2, M2, a, b, mok4),
      add_cong2(Spec.changed(m2), Spec.changed(ma), Spec.changed(M2), Spec.changed(mb), c2, c3)))

def dfin3(+ind: Bool, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +ma: List<&2, Bool>, +mb: List<&2, Bool>, +m2: List<&2, Bool>, +c2: {Spec.changed(m2) == Spec.changed(ma) : Nat},
  pr: {Spec.marks_ok(Xd.Marks{Xd.compact(ind, b, a, mb, m2), m2}, b, a) == True{} : Bool} & {Spec.changed(Xd.compact(ind, b, a, mb, m2)) == Spec.changed(mb) : Nat}) ->
  Spec.Valid(Xd.build_script(Xd.Marks{m2, Xd.compact(ind, b, a, mb, m2)}), a, b) & {Spec.cost(Xd.build_script(Xd.Marks{m2, Xd.compact(ind, b, a, mb, m2)})) == Nat.add(Spec.changed(ma), Spec.changed(mb)) : Nat}:
  match pr:
    case (mok3, c3):
      dfin4(ind, a, b, ma, mb, m2, c2, mok3, c3)

def dfin2(+ind: Bool, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +ma: List<&2, Bool>, +mb: List<&2, Bool>, +m2: List<&2, Bool>, +mok: {Spec.marks_ok(Xd.Marks{m2, mb}, a, b) == True{} : Bool}, +c2: {Spec.changed(m2) == Spec.changed(ma) : Nat}) ->
  Spec.Valid(Xd.build_script(Xd.Marks{m2, Xd.compact(ind, b, a, mb, m2)}), a, b) & {Spec.cost(Xd.build_script(Xd.Marks{m2, Xd.compact(ind, b, a, mb, m2)})) == Nat.add(Spec.changed(ma), Spec.changed(mb)) : Nat}:
  dfin3(ind, a, b, ma, mb, m2, c2, cp_go(ind, b, a, mb, m2, mo_sym(m2, mb, a, b, mok)))

def dfin.a(+ind: Bool, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +ma: List<&2, Bool>, +mb: List<&2, Bool>, pr: {Spec.marks_ok(Xd.Marks{Xd.compact(ind, a, b, ma, mb), mb}, a, b) == True{} : Bool} & {Spec.changed(Xd.compact(ind, a, b, ma, mb)) == Spec.changed(ma) : Nat}) ->
  Spec.Valid(Xd.build_script(Xd.Marks{Xd.compact(ind, a, b, ma, mb), Xd.compact(ind, b, a, mb, Xd.compact(ind, a, b, ma, mb))}), a, b) & {Spec.cost(Xd.build_script(Xd.Marks{Xd.compact(ind, a, b, ma, mb), Xd.compact(ind, b, a, mb, Xd.compact(ind, a, b, ma, mb))})) == Nat.add(Spec.changed(ma), Spec.changed(mb)) : Nat}:
  match pr:
    case (mok, c2):
      dfin2(ind, a, b, ma, mb, Xd.compact(ind, a, b, ma, mb), mok, c2)

def dfin(r: Xd.Run, +ind: Bool, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +ok: {Spec.marks_ok(Spec.marks_of(r), a, b) == True{} : Bool}) ->
  Spec.Valid(Xd.diff.full.h(Xd.diff.fin(ind, a, b, r)), a, b) & {Spec.cost(Xd.diff.full.h(Xd.diff.fin(ind, a, b, r))) == ch(r) : Nat}:
  match r:
    case Xd.Run{Xd.Marks{+ma, +mb}, _, _}:
      dfin.a(ind, a, b, ma, mb, cp_go(ind, a, b, ma, mb, ok))

def fm(f: Xd.Flags) -> Bool:
  match f:
    case Xd.Flags{m, _}:
      m

def dvalid(f: Xd.Flags, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>) -> Spec.Valid(Xd.diff(f, a, b), a, b) & {Spec.cost(Xd.diff(f, a, b)) == ch(Xd.compare(fm(f), a, b)) : Nat}:
  match f:
    case Xd.Flags{+m, +ind}:
      dfin(Xd.compare(m, a, b), ind, a, b, Laws.compare_aligned(m, a, b))

def v_ap2(-H: List<&2, Xd.Hunk>, -a: List<&2, Xd.Rec>, -b: List<&2, Xd.Rec>, v: Spec.Valid(H, a, b)) -> {Spec.apply(H, 0n, Spec.ids(a), 0n, Spec.ids(b)) == Spec.ids(b) : List<&2, Nat>}:
  match v:
    case (_, e):
      e

def v_wf2(-H: List<&2, Xd.Hunk>, -a: List<&2, Xd.Rec>, -b: List<&2, Xd.Rec>, v: Spec.Valid(H, a, b)) -> {Spec.wf(H, True{}, 0n, 0n, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == True{} : Bool}:
  match v:
    case (e, _):
      e

def v_ap(-H: List<&2, Xd.Hunk>, -a: List<&2, Xd.Rec>, -b: List<&2, Xd.Rec>, -X: Type, p: Spec.Valid(H, a, b) & X) -> {Spec.apply(H, 0n, Spec.ids(a), 0n, Spec.ids(b)) == Spec.ids(b) : List<&2, Nat>}:
  match p:
    case (v, _):
      v_ap2(H, a, b, v)

def v_wf(-H: List<&2, Xd.Hunk>, -a: List<&2, Xd.Rec>, -b: List<&2, Xd.Rec>, -X: Type, p: Spec.Valid(H, a, b) & X) -> {Spec.wf(H, True{}, 0n, 0n, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == True{} : Bool}:
  match p:
    case (v, _):
      v_wf2(H, a, b, v)

def v_c(-H: List<&2, Xd.Hunk>, -a: List<&2, Xd.Rec>, -b: List<&2, Xd.Rec>, -c: Nat, p: Spec.Valid(H, a, b) & {Spec.cost(H) == c : Nat}) -> {Spec.cost(H) == c : Nat}:
  match p:
    case (_, e):
      e

def Laws.replays(f, a, b):
  v_ap(Xd.diff(f, a, b), a, b, {Spec.cost(Xd.diff(f, a, b)) == ch(Xd.compare(fm(f), a, b)) : Nat}, dvalid(f, a, b))

def Laws.well_formed(f, a, b):
  v_wf(Xd.diff(f, a, b), a, b, {Spec.cost(Xd.diff(f, a, b)) == ch(Xd.compare(fm(f), a, b)) : Nat}, dvalid(f, a, b))

def Laws.indent_keeps_cost(m, a, b):
  Equal.trans(Nat, Spec.cost(Xd.diff(Xd.Flags{m, True{}}, a, b)), ch(Xd.compare(m, a, b)), Spec.cost(Xd.diff(Xd.Flags{m, False{}}, a, b)),
    v_c(Xd.diff(Xd.Flags{m, True{}}, a, b), a, b, ch(Xd.compare(m, a, b)), dvalid(Xd.Flags{m, True{}}, a, b)),
    sy(Nat, Spec.cost(Xd.diff(Xd.Flags{m, False{}}, a, b)), ch(Xd.compare(m, a, b)), v_c(Xd.diff(Xd.Flags{m, False{}}, a, b), a, b, ch(Xd.compare(m, a, b)), dvalid(Xd.Flags{m, False{}}, a, b))))

# block_added, block_removed
# --------------------------

def PA(g: Xd.Go, -L: Nat) -> Data:
  match g:
    case Xd.GMarks{x, y}:
      {Nat.add(Spec.changed(x), Spec.changed(y)) == L : Nat}
    case _:
      Empty

def gmarks_ch(+d: Nat, +x: List<&2, Bool>, +y: List<&2, Bool>, +par: Nat, +mx: Nat, -L: Nat, pa: {Nat.add(Spec.changed(x), Spec.changed(y)) == L : Nat}) -> {ch(Xd.go(d, 0n, Xd.GMarks{x, y}, par, mx)) == L : Nat}:
  match d:
    case 0n:
      pa
    case 1n+_:
      pa

def go_pa(g: Xd.Go, +d: Nat, +par: Nat, +mx: Nat, -L: Nat, pa: PA(g, L)) -> {ch(Xd.go(d, 0n, g, par, mx)) == L : Nat}:
  match g:
    case Xd.GMarks{+x, +y}:
      gmarks_ch(d, x, y, par, mx, L, pa)
    case Xd.GStart{_, _, _}:
      match pa:
    case Xd.GBad{_, _}:
      match pa:
    case Xd.GBox{_, _, _, _, _, _, _, _, _, _}:
      match pa:

def go_ch(+d: Nat, +m: Bool, +ai: List<&2, Nat>, +bi: List<&2, Nat>, +par: Nat, +mx: Nat, -L: Nat, +pa: PA(Xd.prep(m, mx, ai, bi), L)) -> {ch(Xd.go(d, 1n, Xd.GStart{m, ai, bi}, par, mx)) == L : Nat}:
  match d:
    case 0n:
      go_pa(Xd.prep(m, mx, ai, bi), 0n, par, mx, L, pa)
    case 1n+p:
      go_pa(Xd.prep(m, mx, ai, bi), 1n+p, par, mx, L, pa)

def ch_rep_f(+n: Nat, +acc: List<&2, Bool>) -> {Spec.changed(Xd.repeat(n, False{}, acc)) == Spec.changed(acc) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      ch_rep_f(p, False{} <> acc)

def ch_rep_t(+n: Nat, +acc: List<&2, Bool>) -> {Spec.changed(Xd.repeat(n, True{}, acc)) == Nat.add(n, Spec.changed(acc)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, Spec.changed(Xd.repeat(p, True{}, True{} <> acc)), Nat.add(p, 1n+Spec.changed(acc)), 1n+Nat.add(p, Spec.changed(acc)), ch_rep_t(p, True{} <> acc), add_succ(p, Spec.changed(acc)))

def ch_app(+x: List<&2, Bool>, y: List<&2, Bool>) -> {Spec.changed(List.append(&2, Bool, x, y)) == Nat.add(Spec.changed(x), Spec.changed(y)) : Nat}:
  match x:
    case Nil{}:
      {==}
    case True{} <> +t:
      Equal.cong(Nat, Nat, n => 1n+n, Spec.changed(List.append(&2, Bool, t, y)), Nat.add(Spec.changed(t), Spec.changed(y)), ch_app(t, y))
    case False{} <> +t:
      ch_app(t, y)

def ch_wrap(+k: Nat, +j: Nat, +x: List<&2, Bool>) -> {Spec.changed(Xd.wrap(k, j, x)) == Spec.changed(x) : Nat}:
  +R = Xd.repeat(j, False{}, Nil{})
  Equal.trans(Nat, Spec.changed(Xd.repeat(k, False{}, List.append(&2, Bool, x, R))), Spec.changed(List.append(&2, Bool, x, R)), Spec.changed(x),
    ch_rep_f(k, List.append(&2, Bool, x, R)),
    Equal.trans(Nat, Spec.changed(List.append(&2, Bool, x, R)), Nat.add(Spec.changed(x), Spec.changed(R)), Spec.changed(x),
      ch_app(x, R),
      Equal.trans(Nat, Nat.add(Spec.changed(x), Spec.changed(R)), Nat.add(Spec.changed(x), 0n), Spec.changed(x),
        Equal.cong(Nat, Nat, z => Nat.add(Spec.changed(x), z), Spec.changed(R), 0n, ch_rep_f(j, Nil{})),
        add_zero(Spec.changed(x)))))

def ch_all(+n: Nat) -> {Spec.changed(Xd.repeat(n, True{}, Nil{})) == n : Nat}:
  Equal.trans(Nat, Spec.changed(Xd.repeat(n, True{}, Nil{})), Nat.add(n, 0n), n, ch_rep_t(n, Nil{}), add_zero(n))

def strip_kp(p: List<&2, Nat>, +k: Nat) -> Nat:
  match p:
    case Nil{}:
      k
    case _ <> t:
      strip_kp(t, Nat.add(k, 1n))

def strip_p(+p: List<&2, Nat>, +u: List<&2, Nat>, +v: List<&2, Nat>, +k: Nat) -> {Xd.strip_h(List.append(&2, Nat, p, u), List.append(&2, Nat, p, v), k, Xd.heads_eq(List.append(&2, Nat, p, u), List.append(&2, Nat, p, v))) == Xd.strip_h(u, v, strip_kp(p, k), Xd.heads_eq(u, v)) : Xd.Strip}:
  match p:
    case Nil{}:
      {==}
    case +x <> +t:
      %sy(Bool, Nat.is_eq(x, x), True{}, is_eq_refl(x)) : {Xd.strip_h(x <> List.append(&2, Nat, t, u), x <> List.append(&2, Nat, t, v), k, _) == Xd.strip_h(u, v, strip_kp(t, Nat.add(k, 1n)), Xd.heads_eq(u, v)) : Xd.Strip}
      strip_p(t, u, v, Nat.add(k, 1n))

def nil_app(T: List<&2, Nat>, -x: Nat, -t: List<&2, Nat>, h: {Nil{} == List.append(&2, Nat, T, x <> t) : List<&2, Nat>}) -> Empty:
  match T:
    case Nil{}:
      nil_cons(x, t, h)
    case y <> T1:
      nil_cons(y, List.append(&2, Nat, T1, x <> t), h)

def tail_c(+T1: List<&2, Nat>, +x: Nat, +t: List<&2, Nat>, -y: Nat, -w: List<&2, Nat>, -z: Nat, h: {y <> w == z <> List.append(&2, Nat, T1, x <> t) : List<&2, Nat>}) -> &T2:List<&2, Nat> -> {w == List.append(&2, Nat, T2, t) : List<&2, Nat>}:
  (List.append(&2, Nat, T1, [x]), Equal.trans(List<&2, Nat>, w, List.append(&2, Nat, T1, x <> t), List.append(&2, Nat, List.append(&2, Nat, T1, [x]), t), cons_tail(y, z, w, List.append(&2, Nat, T1, x <> t), h), sy(List<&2, Nat>, List.append(&2, Nat, List.append(&2, Nat, T1, [x]), t), List.append(&2, Nat, T1, x <> t), app_assocN(T1, [x], t))))

def tail_t(T: List<&2, Nat>, +x: Nat, +t: List<&2, Nat>, -y: Nat, -w: List<&2, Nat>, h: {y <> w == List.append(&2, Nat, T, x <> t) : List<&2, Nat>}) -> &T2:List<&2, Nat> -> {w == List.append(&2, Nat, T2, t) : List<&2, Nat>}:
  match T:
    case Nil{}:
      (Nil{}, cons_tail(y, x, w, t, h))
    case z <> T1:
      tail_c(T1, x, t, y, w, z, h)

def suf_step(-t: List<&2, Nat>, -w: List<&2, Nat>, -R: Type, p: &T2:List<&2, Nat> -> {w == List.append(&2, Nat, T2, t) : List<&2, Nat>}, ih: @T2:List<&2, Nat> -> {w == List.append(&2, Nat, T2, t) : List<&2, Nat>} -> R) -> R:
  match p:
    case (T2, h2):
      ih(T2, h2)

def suf_eq(eq: Bool, +x: Nat, +t: List<&2, Nat>, +y: Nat, +w: List<&2, Nat>, +T: List<&2, Nat>, +k: Nat, +h: {y <> w == List.append(&2, Nat, T, x <> t) : List<&2, Nat>},
  ih: @T2:List<&2, Nat> -> {w == List.append(&2, Nat, T2, t) : List<&2, Nat>} -> (&T3:List<&2, Nat> -> {sb(Xd.strip_h(t, w, Nat.add(k, 1n), Xd.heads_eq(t, w))) == List.append(&2, Nat, T3, sa(Xd.strip_h(t, w, Nat.add(k, 1n), Xd.heads_eq(t, w)))) : List<&2, Nat>})) ->
  &T2:List<&2, Nat> -> {sb(Xd.strip_h(x <> t, y <> w, k, eq)) == List.append(&2, Nat, T2, sa(Xd.strip_h(x <> t, y <> w, k, eq))) : List<&2, Nat>}:
  match eq:
    case False{}:
      (T, h)
    case True{}:
      suf_step(t, w, &T3:List<&2, Nat> -> {sb(Xd.strip_h(t, w, Nat.add(k, 1n), Xd.heads_eq(t, w))) == List.append(&2, Nat, T3, sa(Xd.strip_h(t, w, Nat.add(k, 1n), Xd.heads_eq(t, w)))) : List<&2, Nat>}, tail_t(T, x, t, y, w, h), ih)

def suf(u: List<&2, Nat>, +v: List<&2, Nat>, +T: List<&2, Nat>, +k: Nat, eq: Bool, +h: {v == List.append(&2, Nat, T, u) : List<&2, Nat>}) -> &T2:List<&2, Nat> -> {sb(Xd.strip_h(u, v, k, eq)) == List.append(&2, Nat, T2, sa(Xd.strip_h(u, v, k, eq))) : List<&2, Nat>}:
  match u v:
    case Nil{} _:
      (v, sy(List<&2, Nat>, List.append(&2, Nat, v, Nil{}), v, app_nil(&2, Nat, v)))
    case +x <> +t Nil{}:
      absurd(&T2:List<&2, Nat> -> {sb(Xd.strip_h(x <> t, Nil{}, k, eq)) == List.append(&2, Nat, T2, sa(Xd.strip_h(x <> t, Nil{}, k, eq))) : List<&2, Nat>}, nil_app(T, x, t, h))
    case +x <> +t +y <> +w:
      suf_eq(eq, x, t, y, w, T, k, h, T2 => h2 => suf(t, w, T2, Nat.add(k, 1n), Xd.heads_eq(t, w), h2))

def pre_nil(+ra: List<&2, Nat>, +Z: List<&2, Nat>, +k: Nat) -> {sa(Xd.strip_h(ra, List.append(&2, Nat, ra, Z), k, Xd.heads_eq(ra, List.append(&2, Nat, ra, Z)))) == Nil{} : List<&2, Nat>}:
  match ra:
    case Nil{}:
      {==}
    case +x <> +t:
      %sy(Bool, Nat.is_eq(x, x), True{}, is_eq_refl(x)) : {sa(Xd.strip_h(x <> t, x <> List.append(&2, Nat, t, Z), k, _)) == Nil{} : List<&2, Nat>}
      pre_nil(t, Z, Nat.add(k, 1n))

def pa_added(+k: Nat, +j: Nat, +B: Nat, -L: Nat, e: {B == L : Nat}) -> {Nat.add(Spec.changed(Xd.wrap(k, j, Nil{})), Spec.changed(Xd.wrap(k, j, Xd.repeat(B, True{}, Nil{})))) == L : Nat}:
  Equal.trans(Nat, Nat.add(Spec.changed(Xd.wrap(k, j, Nil{})), Spec.changed(Xd.wrap(k, j, Xd.repeat(B, True{}, Nil{})))), Nat.add(0n, Spec.changed(Xd.repeat(B, True{}, Nil{}))), L,
    add_cong2(Spec.changed(Xd.wrap(k, j, Nil{})), 0n, Spec.changed(Xd.wrap(k, j, Xd.repeat(B, True{}, Nil{}))), Spec.changed(Xd.repeat(B, True{}, Nil{})), ch_wrap(k, j, Nil{}), ch_wrap(k, j, Xd.repeat(B, True{}, Nil{}))),
    Equal.trans(Nat, Spec.changed(Xd.repeat(B, True{}, Nil{})), B, L, ch_all(B), e))

def mid_added(b: List<&2, Nat>, +mn: Bool, +mx: Nat, +k: Nat, +j: Nat, -L: Nat, +e: {List.length(&2, Nat, b) == L : Nat}) -> PA(Xd.prep.mid(mn, mx, k, j, Nil{}, b), L):
  match b:
    case Nil{}:
      pa_added(k, j, 0n, L, e)
    case x <> t:
      pa_added(k, j, 1n+List.length(&2, Nat, t), L, e)

def tail_block(S2: Xd.Strip, +mn: Bool, +mx: Nat, +k: Nat, -L: Nat, ea: {sa(S2) == Nil{} : List<&2, Nat>}, el: {List.length(&2, Nat, sb(S2)) == L : Nat}) -> PA(Xd.prep.tail(mn, mx, k, S2), L):
  match S2:
    case Xd.Strip{+ra2, +rb2, +j}:
      %sy(List<&2, Nat>, ra2, Nil{}, ea) : PA(Xd.prep.mid(mn, mx, k, j, List.reverse(&2, Nat, _), List.reverse(&2, Nat, rb2)), L)
      mid_added(List.reverse(&2, Nat, rb2), mn, mx, k, j, L, Equal.trans(Nat, List.length(&2, Nat, List.reverse(&2, Nat, rb2)), List.length(&2, Nat, rb2), L, rev_len(rb2), el))

def add_cancel(+x: Nat, +y: Nat, +z: Nat, e: {Nat.add(x, y) == Nat.add(x, z) : Nat}) -> {y == z : Nat}:
  match x:
    case 0n:
      e
    case 1n+p:
      add_cancel(p, y, z, succ_inj(Nat.add(p, y), Nat.add(p, z), e))

def len_rx(+rx: List<&2, Nat>, +R: List<&2, Nat>, +sa2: List<&2, Nat>, e1: {rx == List.append(&2, Nat, R, sa2) : List<&2, Nat>}, ea: {sa2 == Nil{} : List<&2, Nat>}) -> {List.length(&2, Nat, rx) == List.length(&2, Nat, R) : Nat}:
  %sy(List<&2, Nat>, rx, List.append(&2, Nat, R, sa2), e1) : {List.length(&2, Nat, _) == List.length(&2, Nat, R) : Nat}
  %sy(List<&2, Nat>, sa2, Nil{}, ea) : {List.length(&2, Nat, List.append(&2, Nat, R, _)) == List.length(&2, Nat, R) : Nat}
  Equal.cong(List<&2, Nat>, Nat, z => List.length(&2, Nat, z), List.append(&2, Nat, R, Nil{}), R, app_nil(&2, Nat, R))

def len_sb(+rx: List<&2, Nat>, +Z: List<&2, Nat>, +R: List<&2, Nat>, +sa2: List<&2, Nat>, +sb2: List<&2, Nat>, e1: {rx == List.append(&2, Nat, R, sa2) : List<&2, Nat>}, e2: {List.append(&2, Nat, rx, Z) == List.append(&2, Nat, R, sb2) : List<&2, Nat>}, ea: {sa2 == Nil{} : List<&2, Nat>}) -> {List.length(&2, Nat, sb2) == List.length(&2, Nat, Z) : Nat}:
  +lx = {len_rx(rx, R, sa2, e1, ea) : {List.length(&2, Nat, rx) == List.length(&2, Nat, R) : Nat}}
  +e3 = {Equal.trans(Nat, Nat.add(List.length(&2, Nat, R), List.length(&2, Nat, Z)), Nat.add(List.length(&2, Nat, rx), List.length(&2, Nat, Z)), Nat.add(List.length(&2, Nat, R), List.length(&2, Nat, sb2)),
      Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, Nat, Z)), List.length(&2, Nat, R), List.length(&2, Nat, rx), sy(Nat, List.length(&2, Nat, rx), List.length(&2, Nat, R), lx)),
      Equal.trans(Nat, Nat.add(List.length(&2, Nat, rx), List.length(&2, Nat, Z)), List.length(&2, Nat, List.append(&2, Nat, rx, Z)), Nat.add(List.length(&2, Nat, R), List.length(&2, Nat, sb2)),
        sy(Nat, List.length(&2, Nat, List.append(&2, Nat, rx, Z)), Nat.add(List.length(&2, Nat, rx), List.length(&2, Nat, Z)), len_app(rx, Z)),
        Equal.trans(Nat, List.length(&2, Nat, List.append(&2, Nat, rx, Z)), List.length(&2, Nat, List.append(&2, Nat, R, sb2)), Nat.add(List.length(&2, Nat, R), List.length(&2, Nat, sb2)), Equal.cong(List<&2, Nat>, Nat, z => List.length(&2, Nat, z), List.append(&2, Nat, rx, Z), List.append(&2, Nat, R, sb2), e2), len_app(R, sb2)))) : {Nat.add(List.length(&2, Nat, R), List.length(&2, Nat, Z)) == Nat.add(List.length(&2, Nat, R), List.length(&2, Nat, sb2)) : Nat}}
  sy(Nat, List.length(&2, Nat, Z), List.length(&2, Nat, sb2), add_cancel(List.length(&2, Nat, R), List.length(&2, Nat, Z), List.length(&2, Nat, sb2), e3))

def hb_el(+rx: List<&2, Nat>, +Z: List<&2, Nat>, -L: Nat, w: Wit(rx, List.append(&2, Nat, rx, Z), 0n, Xd.heads_eq(rx, List.append(&2, Nat, rx, Z))), +ea: {sa(Xd.strip_h(rx, List.append(&2, Nat, rx, Z), 0n, Xd.heads_eq(rx, List.append(&2, Nat, rx, Z)))) == Nil{} : List<&2, Nat>}, +lt: {List.length(&2, Nat, Z) == L : Nat}) ->
  {List.length(&2, Nat, sb(Xd.strip_h(rx, List.append(&2, Nat, rx, Z), 0n, Xd.heads_eq(rx, List.append(&2, Nat, rx, Z))))) == L : Nat}:
  match w:
    case (e1, (e2, _)):
      Equal.trans(Nat, List.length(&2, Nat, sb(Xd.strip_h(rx, List.append(&2, Nat, rx, Z), 0n, Xd.heads_eq(rx, List.append(&2, Nat, rx, Z))))), List.length(&2, Nat, Z), L,
        len_sb(rx, Z, spre(rx, List.append(&2, Nat, rx, Z), Xd.heads_eq(rx, List.append(&2, Nat, rx, Z))), sa(Xd.strip_h(rx, List.append(&2, Nat, rx, Z), 0n, Xd.heads_eq(rx, List.append(&2, Nat, rx, Z)))), sb(Xd.strip_h(rx, List.append(&2, Nat, rx, Z), 0n, Xd.heads_eq(rx, List.append(&2, Nat, rx, Z)))), e1, e2, ea), lt)

def head_block(S: Xd.Strip, +mn: Bool, +mx: Nat, +T: List<&2, Nat>, -L: Nat, h: {sb(S) == List.append(&2, Nat, T, sa(S)) : List<&2, Nat>}, lt: {List.length(&2, Nat, T) == L : Nat}) -> PA(Xd.prep.head(mn, mx, S), L):
  match S:
    case Xd.Strip{+x, +y, +k}:
      +rx = List.reverse(&2, Nat, x)
      +ry = List.reverse(&2, Nat, y)
      +Z = List.reverse(&2, Nat, T)
      +e0 = {Equal.trans(List<&2, Nat>, ry, List.reverse(&2, Nat, List.append(&2, Nat, T, x)), List.append(&2, Nat, rx, Z), Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.reverse(&2, Nat, z), y, List.append(&2, Nat, T, x), h), rev_app(T, x)) : {ry == List.append(&2, Nat, rx, Z) : List<&2, Nat>}}
      %sy(List<&2, Nat>, ry, List.append(&2, Nat, rx, Z), e0) : PA(Xd.prep.tail(mn, mx, k, Xd.strip_h(rx, _, 0n, Xd.heads_eq(rx, _))), L)
      tail_block(Xd.strip_h(rx, List.append(&2, Nat, rx, Z), 0n, Xd.heads_eq(rx, List.append(&2, Nat, rx, Z))), mn, mx, k, L, pre_nil(rx, Z, 0n),
        hb_el(rx, Z, L, strip_wit(rx, List.append(&2, Nat, rx, Z), 0n, Xd.heads_eq(rx, List.append(&2, Nat, rx, Z)), {==}), pre_nil(rx, Z, 0n), Equal.trans(Nat, List.length(&2, Nat, Z), List.length(&2, Nat, T), L, rev_len(T), lt)))

def lenT(+r: List<&2, Nat>, +q: List<&2, Nat>, +Pre: List<&2, Nat>, +sa1: List<&2, Nat>, +sb1: List<&2, Nat>, +T2: List<&2, Nat>, e1: {q == List.append(&2, Nat, Pre, sa1) : List<&2, Nat>}, e2: {List.append(&2, Nat, r, q) == List.append(&2, Nat, Pre, sb1) : List<&2, Nat>}, h: {sb1 == List.append(&2, Nat, T2, sa1) : List<&2, Nat>}) -> {List.length(&2, Nat, T2) == List.length(&2, Nat, r) : Nat}:
  +lq = {Equal.trans(Nat, List.length(&2, Nat, q), List.length(&2, Nat, List.append(&2, Nat, Pre, sa1)), Nat.add(List.length(&2, Nat, Pre), List.length(&2, Nat, sa1)), Equal.cong(List<&2, Nat>, Nat, z => List.length(&2, Nat, z), q, List.append(&2, Nat, Pre, sa1), e1), len_app(Pre, sa1)) : {List.length(&2, Nat, q) == Nat.add(List.length(&2, Nat, Pre), List.length(&2, Nat, sa1)) : Nat}}
  +lsb = {Equal.trans(Nat, List.length(&2, Nat, sb1), List.length(&2, Nat, List.append(&2, Nat, T2, sa1)), Nat.add(List.length(&2, Nat, T2), List.length(&2, Nat, sa1)), Equal.cong(List<&2, Nat>, Nat, z => List.length(&2, Nat, z), sb1, List.append(&2, Nat, T2, sa1), h), len_app(T2, sa1)) : {List.length(&2, Nat, sb1) == Nat.add(List.length(&2, Nat, T2), List.length(&2, Nat, sa1)) : Nat}}
  +lrq = {Equal.trans(Nat, Nat.add(List.length(&2, Nat, r), List.length(&2, Nat, q)), List.length(&2, Nat, List.append(&2, Nat, r, q)), Nat.add(List.length(&2, Nat, Pre), List.length(&2, Nat, sb1)), sy(Nat, List.length(&2, Nat, List.append(&2, Nat, r, q)), Nat.add(List.length(&2, Nat, r), List.length(&2, Nat, q)), len_app(r, q)), Equal.trans(Nat, List.length(&2, Nat, List.append(&2, Nat, r, q)), List.length(&2, Nat, List.append(&2, Nat, Pre, sb1)), Nat.add(List.length(&2, Nat, Pre), List.length(&2, Nat, sb1)), Equal.cong(List<&2, Nat>, Nat, z => List.length(&2, Nat, z), List.append(&2, Nat, r, q), List.append(&2, Nat, Pre, sb1), e2), len_app(Pre, sb1))) : {Nat.add(List.length(&2, Nat, r), List.length(&2, Nat, q)) == Nat.add(List.length(&2, Nat, Pre), List.length(&2, Nat, sb1)) : Nat}}
  +X = Nat.add(List.length(&2, Nat, Pre), List.length(&2, Nat, sa1))
  sy(Nat, List.length(&2, Nat, r), List.length(&2, Nat, T2), add_cancel(X, List.length(&2, Nat, r), List.length(&2, Nat, T2),
    Equal.trans(Nat, Nat.add(X, List.length(&2, Nat, r)), Nat.add(List.length(&2, Nat, r), X), Nat.add(X, List.length(&2, Nat, T2)), add_comm(X, List.length(&2, Nat, r)),
      Equal.trans(Nat, Nat.add(List.length(&2, Nat, r), X), Nat.add(List.length(&2, Nat, r), List.length(&2, Nat, q)), Nat.add(X, List.length(&2, Nat, T2)), Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, Nat, r), z), X, List.length(&2, Nat, q), sy(Nat, List.length(&2, Nat, q), X, lq)),
        Equal.trans(Nat, Nat.add(List.length(&2, Nat, r), List.length(&2, Nat, q)), Nat.add(List.length(&2, Nat, Pre), List.length(&2, Nat, sb1)), Nat.add(X, List.length(&2, Nat, T2)), lrq,
          Equal.trans(Nat, Nat.add(List.length(&2, Nat, Pre), List.length(&2, Nat, sb1)), Nat.add(List.length(&2, Nat, Pre), Nat.add(List.length(&2, Nat, T2), List.length(&2, Nat, sa1))), Nat.add(X, List.length(&2, Nat, T2)), Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, Nat, Pre), z), List.length(&2, Nat, sb1), Nat.add(List.length(&2, Nat, T2), List.length(&2, Nat, sa1)), lsb),
            Equal.trans(Nat, Nat.add(List.length(&2, Nat, Pre), Nat.add(List.length(&2, Nat, T2), List.length(&2, Nat, sa1))), Nat.add(List.length(&2, Nat, Pre), Nat.add(List.length(&2, Nat, sa1), List.length(&2, Nat, T2))), Nat.add(X, List.length(&2, Nat, T2)),
              Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, Nat, Pre), z), Nat.add(List.length(&2, Nat, T2), List.length(&2, Nat, sa1)), Nat.add(List.length(&2, Nat, sa1), List.length(&2, Nat, T2)), add_comm(List.length(&2, Nat, T2), List.length(&2, Nat, sa1))),
              sy(Nat, Nat.add(X, List.length(&2, Nat, T2)), Nat.add(List.length(&2, Nat, Pre), Nat.add(List.length(&2, Nat, sa1), List.length(&2, Nat, T2))), add_assoc(List.length(&2, Nat, Pre), List.length(&2, Nat, sa1), List.length(&2, Nat, T2))))))))))

def bc_go(+q: List<&2, Nat>, +r: List<&2, Nat>, +K: Nat, +mn: Bool, +mx: Nat, +T2: List<&2, Nat>, +e1: {q == List.append(&2, Nat, spre(q, List.append(&2, Nat, r, q), Xd.heads_eq(q, List.append(&2, Nat, r, q))), sa(Xd.strip_h(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q))))) : List<&2, Nat>}, +e2: {List.append(&2, Nat, r, q) == List.append(&2, Nat, spre(q, List.append(&2, Nat, r, q), Xd.heads_eq(q, List.append(&2, Nat, r, q))), sb(Xd.strip_h(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q))))) : List<&2, Nat>}, +h: {sb(Xd.strip_h(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q)))) == List.append(&2, Nat, T2, sa(Xd.strip_h(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q))))) : List<&2, Nat>}) ->
  PA(Xd.prep.head(mn, mx, Xd.strip_h(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q)))), List.length(&2, Nat, r)):
  head_block(Xd.strip_h(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q))), mn, mx, T2, List.length(&2, Nat, r), h,
    lenT(r, q, spre(q, List.append(&2, Nat, r, q), Xd.heads_eq(q, List.append(&2, Nat, r, q))), sa(Xd.strip_h(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q)))), sb(Xd.strip_h(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q)))), T2, e1, e2, h))

def bc_pair(+q: List<&2, Nat>, +r: List<&2, Nat>, +K: Nat, +mn: Bool, +mx: Nat,
  w: Wit(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q))),
  p: &T2:List<&2, Nat> -> {sb(Xd.strip_h(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q)))) == List.append(&2, Nat, T2, sa(Xd.strip_h(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q))))) : List<&2, Nat>}) ->
  PA(Xd.prep.head(mn, mx, Xd.strip_h(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q)))), List.length(&2, Nat, r)):
  match w:
    case (e1, (e2, _)):
      match p:
        case (T2, h):
          bc_go(q, r, K, mn, mx, T2, e1, e2, h)

def block_core(+p: List<&2, Nat>, +q: List<&2, Nat>, +r: List<&2, Nat>, +mn: Bool, +mx: Nat) -> PA(Xd.prep(mn, mx, List.append(&2, Nat, p, q), List.append(&2, Nat, p, List.append(&2, Nat, r, q))), List.length(&2, Nat, r)):
  +K = strip_kp(p, 0n)
  %sy(Xd.Strip, Xd.strip_h(List.append(&2, Nat, p, q), List.append(&2, Nat, p, List.append(&2, Nat, r, q)), 0n, Xd.heads_eq(List.append(&2, Nat, p, q), List.append(&2, Nat, p, List.append(&2, Nat, r, q)))), Xd.strip_h(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q))), strip_p(p, q, List.append(&2, Nat, r, q), 0n)) : PA(Xd.prep.head(mn, mx, _), List.length(&2, Nat, r))
  bc_pair(q, r, K, mn, mx, strip_wit(q, List.append(&2, Nat, r, q), K, Xd.heads_eq(q, List.append(&2, Nat, r, q)), {==}), suf(q, List.append(&2, Nat, r, q), r, K, Xd.heads_eq(q, List.append(&2, Nat, r, q)), {==}))

def rid_app(+p: List<&2, Xd.Rec>, q: List<&2, Xd.Rec>) -> {Xd.rec_ids(List.append(&2, Xd.Rec, p, q)) == List.append(&2, Nat, Xd.rec_ids(p), Xd.rec_ids(q)) : List<&2, Nat>}:
  match p:
    case Nil{}:
      {==}
    case Xd.Rec{+i, _} <> +t:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => i <> z, Xd.rec_ids(List.append(&2, Xd.Rec, t, q)), List.append(&2, Nat, Xd.rec_ids(t), Xd.rec_ids(q)), rid_app(t, q))

def pa_add_cast(+m: Bool, +mx: Nat, +p: List<&2, Xd.Rec>, +q: List<&2, Xd.Rec>, +r: List<&2, Xd.Rec>) ->
  PA(Xd.prep(m, mx, Xd.rec_ids(List.append(&2, Xd.Rec, p, q)), Xd.rec_ids(List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)))), List.length(&2, Xd.Rec, r)):
  %rec_len(r) : PA(Xd.prep(m, mx, Xd.rec_ids(List.append(&2, Xd.Rec, p, q)), Xd.rec_ids(List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)))), _)
  %sy(List<&2, Nat>, Xd.rec_ids(List.append(&2, Xd.Rec, p, q)), List.append(&2, Nat, Xd.rec_ids(p), Xd.rec_ids(q)), rid_app(p, q)) : PA(Xd.prep(m, mx, _, Xd.rec_ids(List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)))), List.length(&2, Nat, Xd.rec_ids(r)))
  %sy(List<&2, Nat>, Xd.rec_ids(List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q))), List.append(&2, Nat, Xd.rec_ids(p), List.append(&2, Nat, Xd.rec_ids(r), Xd.rec_ids(q))), Equal.trans(List<&2, Nat>, Xd.rec_ids(List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q))), List.append(&2, Nat, Xd.rec_ids(p), Xd.rec_ids(List.append(&2, Xd.Rec, r, q))), List.append(&2, Nat, Xd.rec_ids(p), List.append(&2, Nat, Xd.rec_ids(r), Xd.rec_ids(q))), rid_app(p, List.append(&2, Xd.Rec, r, q)), Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, Xd.rec_ids(p), z), Xd.rec_ids(List.append(&2, Xd.Rec, r, q)), List.append(&2, Nat, Xd.rec_ids(r), Xd.rec_ids(q)), rid_app(r, q)))) : PA(Xd.prep(m, mx, List.append(&2, Nat, Xd.rec_ids(p), Xd.rec_ids(q)), _), List.length(&2, Nat, Xd.rec_ids(r)))
  block_core(Xd.rec_ids(p), Xd.rec_ids(q), Xd.rec_ids(r), m, mx)

def ch_blk(+m: Bool, +p: List<&2, Xd.Rec>, +q: List<&2, Xd.Rec>, +r: List<&2, Xd.Rec>) -> {ch(Xd.compare(m, List.append(&2, Xd.Rec, p, q), List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)))) == List.length(&2, Xd.Rec, r) : Nat}:
  +A = List.append(&2, Xd.Rec, p, q)
  +B = List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q))
  +ai = Xd.rec_ids(A)
  +bi = Xd.rec_ids(B)
  +n = List.length(&2, Nat, ai)
  +l = List.length(&2, Nat, bi)
  +root = Xd.bogosqrt.go(48n, Nat.add(Nat.add(n, l), 3n), 1n)
  +mx = Xd.nat_pick(Nat.is_gt(root, 256n), root, 256n)
  go_ch(Nat.add(n, l), m, ai, bi, 6n, mx, List.length(&2, Xd.Rec, r), pa_add_cast(m, mx, p, q, r))

def Laws.block_added(f, p, q, r):
  Equal.trans(Nat, Spec.cost(Xd.diff(f, List.append(&2, Xd.Rec, p, q), List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)))), ch(Xd.compare(fm(f), List.append(&2, Xd.Rec, p, q), List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)))), List.length(&2, Xd.Rec, r),
    v_c(Xd.diff(f, List.append(&2, Xd.Rec, p, q), List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q))), List.append(&2, Xd.Rec, p, q), List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)), ch(Xd.compare(fm(f), List.append(&2, Xd.Rec, p, q), List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)))), dvalid(f, List.append(&2, Xd.Rec, p, q), List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)))),
    ch_blk(fm(f), p, q, r))

def suf2_eq(eq: Bool, +x: Nat, +t: List<&2, Nat>, +y: Nat, +w: List<&2, Nat>, +T: List<&2, Nat>, +k: Nat, +h: {x <> t == List.append(&2, Nat, T, y <> w) : List<&2, Nat>},
  ih: @T2:List<&2, Nat> -> {t == List.append(&2, Nat, T2, w) : List<&2, Nat>} -> (&T3:List<&2, Nat> -> {sa(Xd.strip_h(t, w, Nat.add(k, 1n), Xd.heads_eq(t, w))) == List.append(&2, Nat, T3, sb(Xd.strip_h(t, w, Nat.add(k, 1n), Xd.heads_eq(t, w)))) : List<&2, Nat>})) ->
  &T2:List<&2, Nat> -> {sa(Xd.strip_h(x <> t, y <> w, k, eq)) == List.append(&2, Nat, T2, sb(Xd.strip_h(x <> t, y <> w, k, eq))) : List<&2, Nat>}:
  match eq:
    case False{}:
      (T, h)
    case True{}:
      suf_step(w, t, &T3:List<&2, Nat> -> {sa(Xd.strip_h(t, w, Nat.add(k, 1n), Xd.heads_eq(t, w))) == List.append(&2, Nat, T3, sb(Xd.strip_h(t, w, Nat.add(k, 1n), Xd.heads_eq(t, w)))) : List<&2, Nat>}, tail_t(T, y, w, x, t, h), ih)

def suf2(v: List<&2, Nat>, +u: List<&2, Nat>, +T: List<&2, Nat>, +k: Nat, eq: Bool, +h: {u == List.append(&2, Nat, T, v) : List<&2, Nat>}) -> &T2:List<&2, Nat> -> {sa(Xd.strip_h(u, v, k, eq)) == List.append(&2, Nat, T2, sb(Xd.strip_h(u, v, k, eq))) : List<&2, Nat>}:
  match v u:
    case Nil{} Nil{}:
      (Nil{}, {==})
    case Nil{} +x <> +t:
      (x <> t, sy(List<&2, Nat>, List.append(&2, Nat, x <> t, Nil{}), x <> t, app_nil(&2, Nat, x <> t)))
    case +y <> +w Nil{}:
      absurd(&T2:List<&2, Nat> -> {sa(Xd.strip_h(Nil{}, y <> w, k, eq)) == List.append(&2, Nat, T2, sb(Xd.strip_h(Nil{}, y <> w, k, eq))) : List<&2, Nat>}, nil_app(T, y, w, h))
    case +y <> +w +x <> +t:
      suf2_eq(eq, x, t, y, w, T, k, h, T2 => h2 => suf2(w, t, T2, Nat.add(k, 1n), Xd.heads_eq(t, w), h2))

def pre_nil2z(Z: List<&2, Nat>, +k: Nat) -> {sb(Xd.strip_h(Z, Nil{}, k, Xd.heads_eq(Z, Nil{}))) == Nil{} : List<&2, Nat>}:
  match Z:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

def pre_nil2(+rb: List<&2, Nat>, +Z: List<&2, Nat>, +k: Nat) -> {sb(Xd.strip_h(List.append(&2, Nat, rb, Z), rb, k, Xd.heads_eq(List.append(&2, Nat, rb, Z), rb))) == Nil{} : List<&2, Nat>}:
  match rb:
    case Nil{}:
      pre_nil2z(Z, k)
    case +x <> +t:
      %sy(Bool, Nat.is_eq(x, x), True{}, is_eq_refl(x)) : {sb(Xd.strip_h(x <> List.append(&2, Nat, t, Z), x <> t, k, _)) == Nil{} : List<&2, Nat>}
      pre_nil2(t, Z, Nat.add(k, 1n))

def pa_removed(+k: Nat, +j: Nat, +B: Nat, -L: Nat, e: {B == L : Nat}) -> {Nat.add(Spec.changed(Xd.wrap(k, j, Xd.repeat(B, True{}, Nil{}))), Spec.changed(Xd.wrap(k, j, Nil{}))) == L : Nat}:
  Equal.trans(Nat, Nat.add(Spec.changed(Xd.wrap(k, j, Xd.repeat(B, True{}, Nil{}))), Spec.changed(Xd.wrap(k, j, Nil{}))), Nat.add(Spec.changed(Xd.repeat(B, True{}, Nil{})), 0n), L,
    add_cong2(Spec.changed(Xd.wrap(k, j, Xd.repeat(B, True{}, Nil{}))), Spec.changed(Xd.repeat(B, True{}, Nil{})), Spec.changed(Xd.wrap(k, j, Nil{})), 0n, ch_wrap(k, j, Xd.repeat(B, True{}, Nil{})), ch_wrap(k, j, Nil{})),
    Equal.trans(Nat, Nat.add(Spec.changed(Xd.repeat(B, True{}, Nil{})), 0n), Spec.changed(Xd.repeat(B, True{}, Nil{})), L, add_zero(Spec.changed(Xd.repeat(B, True{}, Nil{}))),
      Equal.trans(Nat, Spec.changed(Xd.repeat(B, True{}, Nil{})), B, L, ch_all(B), e)))

def mid_removed(a: List<&2, Nat>, +mn: Bool, +mx: Nat, +k: Nat, +j: Nat, -L: Nat, +e: {List.length(&2, Nat, a) == L : Nat}) -> PA(Xd.prep.mid(mn, mx, k, j, a, Nil{}), L):
  match a:
    case Nil{}:
      pa_added(k, j, 0n, L, e)
    case x <> t:
      pa_removed(k, j, 1n+List.length(&2, Nat, t), L, e)

def tail_block2(S2: Xd.Strip, +mn: Bool, +mx: Nat, +k: Nat, -L: Nat, ea: {sb(S2) == Nil{} : List<&2, Nat>}, el: {List.length(&2, Nat, sa(S2)) == L : Nat}) -> PA(Xd.prep.tail(mn, mx, k, S2), L):
  match S2:
    case Xd.Strip{+ra2, +rb2, +j}:
      %sy(List<&2, Nat>, rb2, Nil{}, ea) : PA(Xd.prep.mid(mn, mx, k, j, List.reverse(&2, Nat, ra2), List.reverse(&2, Nat, _)), L)
      mid_removed(List.reverse(&2, Nat, ra2), mn, mx, k, j, L, Equal.trans(Nat, List.length(&2, Nat, List.reverse(&2, Nat, ra2)), List.length(&2, Nat, ra2), L, rev_len(ra2), el))

def hb_el2(+ry: List<&2, Nat>, +Z: List<&2, Nat>, -L: Nat, w: Wit(List.append(&2, Nat, ry, Z), ry, 0n, Xd.heads_eq(List.append(&2, Nat, ry, Z), ry)), +ea: {sb(Xd.strip_h(List.append(&2, Nat, ry, Z), ry, 0n, Xd.heads_eq(List.append(&2, Nat, ry, Z), ry))) == Nil{} : List<&2, Nat>}, +lt: {List.length(&2, Nat, Z) == L : Nat}) ->
  {List.length(&2, Nat, sa(Xd.strip_h(List.append(&2, Nat, ry, Z), ry, 0n, Xd.heads_eq(List.append(&2, Nat, ry, Z), ry)))) == L : Nat}:
  match w:
    case (e1, (e2, _)):
      Equal.trans(Nat, List.length(&2, Nat, sa(Xd.strip_h(List.append(&2, Nat, ry, Z), ry, 0n, Xd.heads_eq(List.append(&2, Nat, ry, Z), ry)))), List.length(&2, Nat, Z), L,
        len_sb(ry, Z, spre(List.append(&2, Nat, ry, Z), ry, Xd.heads_eq(List.append(&2, Nat, ry, Z), ry)), sb(Xd.strip_h(List.append(&2, Nat, ry, Z), ry, 0n, Xd.heads_eq(List.append(&2, Nat, ry, Z), ry))), sa(Xd.strip_h(List.append(&2, Nat, ry, Z), ry, 0n, Xd.heads_eq(List.append(&2, Nat, ry, Z), ry))), e2, e1, ea), lt)

def head_block2(S: Xd.Strip, +mn: Bool, +mx: Nat, +T: List<&2, Nat>, -L: Nat, h: {sa(S) == List.append(&2, Nat, T, sb(S)) : List<&2, Nat>}, lt: {List.length(&2, Nat, T) == L : Nat}) -> PA(Xd.prep.head(mn, mx, S), L):
  match S:
    case Xd.Strip{+x, +y, +k}:
      +rx = List.reverse(&2, Nat, x)
      +ry = List.reverse(&2, Nat, y)
      +Z = List.reverse(&2, Nat, T)
      +e0 = {Equal.trans(List<&2, Nat>, rx, List.reverse(&2, Nat, List.append(&2, Nat, T, y)), List.append(&2, Nat, ry, Z), Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.reverse(&2, Nat, z), x, List.append(&2, Nat, T, y), h), rev_app(T, y)) : {rx == List.append(&2, Nat, ry, Z) : List<&2, Nat>}}
      %sy(List<&2, Nat>, rx, List.append(&2, Nat, ry, Z), e0) : PA(Xd.prep.tail(mn, mx, k, Xd.strip_h(_, ry, 0n, Xd.heads_eq(_, ry))), L)
      tail_block2(Xd.strip_h(List.append(&2, Nat, ry, Z), ry, 0n, Xd.heads_eq(List.append(&2, Nat, ry, Z), ry)), mn, mx, k, L, pre_nil2(ry, Z, 0n),
        hb_el2(ry, Z, L, strip_wit(List.append(&2, Nat, ry, Z), ry, 0n, Xd.heads_eq(List.append(&2, Nat, ry, Z), ry), {==}), pre_nil2(ry, Z, 0n), Equal.trans(Nat, List.length(&2, Nat, Z), List.length(&2, Nat, T), L, rev_len(T), lt)))

def bc2_go(+q: List<&2, Nat>, +r: List<&2, Nat>, +K: Nat, +mn: Bool, +mx: Nat, +T2: List<&2, Nat>, +e1: {List.append(&2, Nat, r, q) == List.append(&2, Nat, spre(List.append(&2, Nat, r, q), q, Xd.heads_eq(List.append(&2, Nat, r, q), q)), sa(Xd.strip_h(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q)))) : List<&2, Nat>}, +e2: {q == List.append(&2, Nat, spre(List.append(&2, Nat, r, q), q, Xd.heads_eq(List.append(&2, Nat, r, q), q)), sb(Xd.strip_h(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q)))) : List<&2, Nat>}, +h: {sa(Xd.strip_h(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q))) == List.append(&2, Nat, T2, sb(Xd.strip_h(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q)))) : List<&2, Nat>}) ->
  PA(Xd.prep.head(mn, mx, Xd.strip_h(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q))), List.length(&2, Nat, r)):
  head_block2(Xd.strip_h(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q)), mn, mx, T2, List.length(&2, Nat, r), h,
    lenT(r, q, spre(List.append(&2, Nat, r, q), q, Xd.heads_eq(List.append(&2, Nat, r, q), q)), sb(Xd.strip_h(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q))), sa(Xd.strip_h(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q))), T2, e2, e1, h))

def bc2_pair(+q: List<&2, Nat>, +r: List<&2, Nat>, +K: Nat, +mn: Bool, +mx: Nat,
  w: Wit(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q)),
  p: &T2:List<&2, Nat> -> {sa(Xd.strip_h(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q))) == List.append(&2, Nat, T2, sb(Xd.strip_h(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q)))) : List<&2, Nat>}) ->
  PA(Xd.prep.head(mn, mx, Xd.strip_h(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q))), List.length(&2, Nat, r)):
  match w:
    case (e1, (e2, _)):
      match p:
        case (T2, h):
          bc2_go(q, r, K, mn, mx, T2, e1, e2, h)

def block_core2(+p: List<&2, Nat>, +q: List<&2, Nat>, +r: List<&2, Nat>, +mn: Bool, +mx: Nat) -> PA(Xd.prep(mn, mx, List.append(&2, Nat, p, List.append(&2, Nat, r, q)), List.append(&2, Nat, p, q)), List.length(&2, Nat, r)):
  +K = strip_kp(p, 0n)
  %sy(Xd.Strip, Xd.strip_h(List.append(&2, Nat, p, List.append(&2, Nat, r, q)), List.append(&2, Nat, p, q), 0n, Xd.heads_eq(List.append(&2, Nat, p, List.append(&2, Nat, r, q)), List.append(&2, Nat, p, q))), Xd.strip_h(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q)), strip_p(p, List.append(&2, Nat, r, q), q, 0n)) : PA(Xd.prep.head(mn, mx, _), List.length(&2, Nat, r))
  bc2_pair(q, r, K, mn, mx, strip_wit(List.append(&2, Nat, r, q), q, K, Xd.heads_eq(List.append(&2, Nat, r, q), q), {==}), suf2(q, List.append(&2, Nat, r, q), r, K, Xd.heads_eq(List.append(&2, Nat, r, q), q), {==}))

def pa_rem_cast(+m: Bool, +mx: Nat, +p: List<&2, Xd.Rec>, +q: List<&2, Xd.Rec>, +r: List<&2, Xd.Rec>) ->
  PA(Xd.prep(m, mx, Xd.rec_ids(List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q))), Xd.rec_ids(List.append(&2, Xd.Rec, p, q))), List.length(&2, Xd.Rec, r)):
  %rec_len(r) : PA(Xd.prep(m, mx, Xd.rec_ids(List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q))), Xd.rec_ids(List.append(&2, Xd.Rec, p, q))), _)
  %sy(List<&2, Nat>, Xd.rec_ids(List.append(&2, Xd.Rec, p, q)), List.append(&2, Nat, Xd.rec_ids(p), Xd.rec_ids(q)), rid_app(p, q)) : PA(Xd.prep(m, mx, Xd.rec_ids(List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q))), _), List.length(&2, Nat, Xd.rec_ids(r)))
  %sy(List<&2, Nat>, Xd.rec_ids(List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q))), List.append(&2, Nat, Xd.rec_ids(p), List.append(&2, Nat, Xd.rec_ids(r), Xd.rec_ids(q))), Equal.trans(List<&2, Nat>, Xd.rec_ids(List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q))), List.append(&2, Nat, Xd.rec_ids(p), Xd.rec_ids(List.append(&2, Xd.Rec, r, q))), List.append(&2, Nat, Xd.rec_ids(p), List.append(&2, Nat, Xd.rec_ids(r), Xd.rec_ids(q))), rid_app(p, List.append(&2, Xd.Rec, r, q)), Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, Xd.rec_ids(p), z), Xd.rec_ids(List.append(&2, Xd.Rec, r, q)), List.append(&2, Nat, Xd.rec_ids(r), Xd.rec_ids(q)), rid_app(r, q)))) : PA(Xd.prep(m, mx, _, List.append(&2, Nat, Xd.rec_ids(p), Xd.rec_ids(q))), List.length(&2, Nat, Xd.rec_ids(r)))
  block_core2(Xd.rec_ids(p), Xd.rec_ids(q), Xd.rec_ids(r), m, mx)

def ch_blk2(+m: Bool, +p: List<&2, Xd.Rec>, +q: List<&2, Xd.Rec>, +r: List<&2, Xd.Rec>) -> {ch(Xd.compare(m, List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)), List.append(&2, Xd.Rec, p, q))) == List.length(&2, Xd.Rec, r) : Nat}:
  +A = List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q))
  +B = List.append(&2, Xd.Rec, p, q)
  +ai = Xd.rec_ids(A)
  +bi = Xd.rec_ids(B)
  +n = List.length(&2, Nat, ai)
  +l = List.length(&2, Nat, bi)
  +root = Xd.bogosqrt.go(48n, Nat.add(Nat.add(n, l), 3n), 1n)
  +mx = Xd.nat_pick(Nat.is_gt(root, 256n), root, 256n)
  go_ch(Nat.add(n, l), m, ai, bi, 6n, mx, List.length(&2, Xd.Rec, r), pa_rem_cast(m, mx, p, q, r))

def Laws.block_removed(f, p, q, r):
  Equal.trans(Nat, Spec.cost(Xd.diff(f, List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)), List.append(&2, Xd.Rec, p, q))), ch(Xd.compare(fm(f), List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)), List.append(&2, Xd.Rec, p, q))), List.length(&2, Xd.Rec, r),
    v_c(Xd.diff(f, List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)), List.append(&2, Xd.Rec, p, q)), List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)), List.append(&2, Xd.Rec, p, q), ch(Xd.compare(fm(f), List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)), List.append(&2, Xd.Rec, p, q))), dvalid(f, List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)), List.append(&2, Xd.Rec, p, q))),
    ch_blk2(fm(f), p, q, r))

# minimal: edit paths
# -------------------
# An edit path is a list of steps. PLB(c, A, B) says that every path from
# A to B costs c or more. Laws.minimal stays open until compare gives PLB.

type Step is Data:
  SD{}
  SI{}
  SM{}

def pv(q: List<&2, Step>, A: List<&2, Nat>, B: List<&2, Nat>) -> Bool:
  match q A B:
    case Nil{} Nil{} Nil{}:
      True{}
    case Nil{} Nil{} _ <> _:
      False{}
    case Nil{} _ <> _ _:
      False{}
    case SD{} <> _ Nil{} _:
      False{}
    case SD{} <> t _ <> a b:
      pv(t, a, b)
    case SI{} <> _ _ Nil{}:
      False{}
    case SI{} <> t a _ <> b:
      pv(t, a, b)
    case SM{} <> _ Nil{} _:
      False{}
    case SM{} <> _ _ <> _ Nil{}:
      False{}
    case SM{} <> t x <> a y <> b:
      Bool.and(Nat.is_eq(x, y), pv(t, a, b))

def pc(q: List<&2, Step>) -> Nat:
  match q:
    case Nil{}:
      0n
    case SD{} <> t:
      1n+pc(t)
    case SI{} <> t:
      1n+pc(t)
    case SM{} <> t:
      pc(t)

def PLB(+c: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>) -> Type:
  @q:List<&2, Step> -> {pv(q, A, B) == True{} : Bool} -> {Nat.is_le(c, pc(q)) == True{} : Bool}

# Stage 1: a valid script is an edit path of the same cost
# --------------------------------------------------------

def reps(n: Nat, +st: Step, rest: List<&2, Step>) -> List<&2, Step>:
  match n:
    case 0n:
      rest
    case 1n+p:
      st <> reps(p, st, rest)

def s2p(s: List<&2, Xd.Hunk>, +at1: Nat, +at2: Nat, +n1: Nat) -> List<&2, Step>:
  match s:
    case Nil{}:
      reps(Nat.sub(n1, at1), SM{}, Nil{})
    case Xd.Hunk{+i1, +i2, +c1, +c2} <> t:
      reps(Nat.sub(i1, at1), SM{}, reps(c1, SD{}, reps(c2, SI{}, s2p(t, Nat.add(i1, c1), Nat.add(i2, c2), n1))))

def pc_m(n: Nat, +X: List<&2, Step>) -> {pc(reps(n, SM{}, X)) == pc(X) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      pc_m(p, X)

def pc_d(+n: Nat, +X: List<&2, Step>) -> {pc(reps(n, SD{}, X)) == Nat.add(n, pc(X)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, pc(reps(p, SD{}, X)), Nat.add(p, pc(X)), pc_d(p, X))

def pc_i(+n: Nat, +X: List<&2, Step>) -> {pc(reps(n, SI{}, X)) == Nat.add(n, pc(X)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, pc(reps(p, SI{}, X)), Nat.add(p, pc(X)), pc_i(p, X))

def s2p_cost(s: List<&2, Xd.Hunk>, +at1: Nat, +at2: Nat, +n1: Nat) -> {pc(s2p(s, at1, at2, n1)) == Spec.cost(s) : Nat}:
  match s:
    case Nil{}:
      pc_m(Nat.sub(n1, at1), Nil{})
    case Xd.Hunk{+i1, +i2, +c1, +c2} <> +t:
      +X = s2p(t, Nat.add(i1, c1), Nat.add(i2, c2), n1)
      +I = reps(c2, SI{}, X)
      +D = reps(c1, SD{}, I)
      Equal.trans(Nat, pc(reps(Nat.sub(i1, at1), SM{}, D)), pc(D), Nat.add(Nat.add(c1, c2), Spec.cost(t)),
        pc_m(Nat.sub(i1, at1), D),
        Equal.trans(Nat, pc(D), Nat.add(c1, pc(I)), Nat.add(Nat.add(c1, c2), Spec.cost(t)),
          pc_d(c1, I),
          Equal.trans(Nat, Nat.add(c1, pc(I)), Nat.add(c1, Nat.add(c2, pc(X))), Nat.add(Nat.add(c1, c2), Spec.cost(t)),
            Equal.cong(Nat, Nat, z => Nat.add(c1, z), pc(I), Nat.add(c2, pc(X)), pc_i(c2, X)),
            Equal.trans(Nat, Nat.add(c1, Nat.add(c2, pc(X))), Nat.add(c1, Nat.add(c2, Spec.cost(t))), Nat.add(Nat.add(c1, c2), Spec.cost(t)),
              Equal.cong(Nat, Nat, z => Nat.add(c1, Nat.add(c2, z)), pc(X), Spec.cost(t), s2p_cost(t, Nat.add(i1, c1), Nat.add(i2, c2), n1)),
              sy(Nat, Nat.add(Nat.add(c1, c2), Spec.cost(t)), Nat.add(c1, Nat.add(c2, Spec.cost(t))), add_assoc(c1, c2, Spec.cost(t)))))))

def pv_self(+A: List<&2, Nat>) -> {pv(reps(List.length(&2, Nat, A), SM{}, Nil{}), A, A) == True{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case +x <> +t:
      and_mk(Nat.is_eq(x, x), pv(reps(List.length(&2, Nat, t), SM{}, Nil{}), t, t), is_eq_refl(x), pv_self(t))

def pv_gap(+T: List<&2, Nat>, +X: List<&2, Step>, +A2: List<&2, Nat>, +B2: List<&2, Nat>, e: {pv(X, A2, B2) == True{} : Bool}) -> {pv(reps(List.length(&2, Nat, T), SM{}, X), List.append(&2, Nat, T, A2), List.append(&2, Nat, T, B2)) == True{} : Bool}:
  match T:
    case Nil{}:
      e
    case +x <> +t:
      and_mk(Nat.is_eq(x, x), pv(reps(List.length(&2, Nat, t), SM{}, X), List.append(&2, Nat, t, A2), List.append(&2, Nat, t, B2)), is_eq_refl(x), pv_gap(t, X, A2, B2, e))

def pv_del(+T: List<&2, Nat>, +X: List<&2, Step>, +A2: List<&2, Nat>, +B: List<&2, Nat>, e: {pv(X, A2, B) == True{} : Bool}) -> {pv(reps(List.length(&2, Nat, T), SD{}, X), List.append(&2, Nat, T, A2), B) == True{} : Bool}:
  match T:
    case Nil{}:
      e
    case _ <> +t:
      pv_del(t, X, A2, B, e)

def pv_ins(+T: List<&2, Nat>, +X: List<&2, Step>, +A: List<&2, Nat>, +B2: List<&2, Nat>, e: {pv(X, A, B2) == True{} : Bool}) -> {pv(reps(List.length(&2, Nat, T), SI{}, X), A, List.append(&2, Nat, T, B2)) == True{} : Bool}:
  match T:
    case Nil{}:
      e
    case _ <> +t:
      pv_ins(t, X, A, B2, e)

def sub_sub(+at: Nat, +i: Nat, +n: Nat, +c: Nat, h: {Nat.is_le(at, i) == True{} : Bool}) -> {Nat.sub(Nat.sub(n, at), Nat.add(Nat.sub(i, at), c)) == Nat.sub(n, Nat.add(i, c)) : Nat}:
  match at i n:
    case 0n _ _:
      %sy(Nat, Nat.sub(n, 0n), n, sub_zero(n)) : {Nat.sub(_, Nat.add(Nat.sub(i, 0n), c)) == Nat.sub(n, Nat.add(i, c)) : Nat}
      %sy(Nat, Nat.sub(i, 0n), i, sub_zero(i)) : {Nat.sub(n, Nat.add(_, c)) == Nat.sub(n, Nat.add(i, c)) : Nat}
      {==}
    case 1n+a 0n _:
      ex_ft({Nat.sub(Nat.sub(n, 1n+a), Nat.add(Nat.sub(0n, 1n+a), c)) == Nat.sub(n, Nat.add(0n, c)) : Nat}, h)
    case 1n+a 1n+b 0n:
      {==}
    case 1n+a 1n+b 1n+m:
      sub_sub(a, b, m, c, h)

def le_bound(+at: Nat, +i: Nat, +n: Nat, +c: Nat, h: {Nat.is_le(at, i) == True{} : Bool}, hn: {Nat.is_le(Nat.add(i, c), n) == True{} : Bool}) -> {Nat.is_le(Nat.add(Nat.sub(i, at), c), Nat.sub(n, at)) == True{} : Bool}:
  match at i n:
    case 0n _ _:
      %sy(Nat, Nat.sub(i, 0n), i, sub_zero(i)) : {Nat.is_le(Nat.add(_, c), Nat.sub(n, 0n)) == True{} : Bool}
      %sy(Nat, Nat.sub(n, 0n), n, sub_zero(n)) : {Nat.is_le(Nat.add(i, c), _) == True{} : Bool}
      hn
    case 1n+a 0n _:
      ex_ft({Nat.is_le(Nat.add(Nat.sub(0n, 1n+a), c), Nat.sub(n, 1n+a)) == True{} : Bool}, h)
    case 1n+a 1n+b 0n:
      ex_ft({Nat.is_le(Nat.add(Nat.sub(1n+b, 1n+a), c), Nat.sub(0n, 1n+a)) == True{} : Bool}, hn)
    case 1n+a 1n+b 1n+m:
      le_bound(a, b, m, c, h, hn)

def le_add_left(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(Nat.add(a, b), c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  le_trans(a, Nat.add(a, b), c, le_add_r(a, b), h)

def sub_le_r(+g: Nat, +c: Nat, +N: Nat, h: {Nat.is_le(Nat.add(g, c), N) == True{} : Bool}) -> {Nat.is_le(c, Nat.sub(N, g)) == True{} : Bool}:
  match g N:
    case 0n _:
      %sy(Nat, Nat.sub(N, 0n), N, sub_zero(N)) : {Nat.is_le(c, _) == True{} : Bool}
      h
    case 1n+p 0n:
      ex_ft({Nat.is_le(c, Nat.sub(0n, 1n+p)) == True{} : Bool}, h)
    case 1n+p 1n+m:
      sub_le_r(p, c, m, h)

def wf_1(+l1: Bool, +l2: Bool, +eq: Bool, +fo: Bool, +pos: Bool, -r: Bool, +w: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r) == True{} : Bool}) -> {l1 == True{} : Bool}:
  and_l(l1, l2, and_l(Bool.and(l1, l2), eq, and_l(Bool.and(Bool.and(l1, l2), eq), fo, and_l(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos, and_l(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r, w)))))

def wf_2(+l1: Bool, +l2: Bool, +eq: Bool, +fo: Bool, +pos: Bool, -r: Bool, +w: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r) == True{} : Bool}) -> {l2 == True{} : Bool}:
  and_r(l1, l2, and_l(Bool.and(l1, l2), eq, and_l(Bool.and(Bool.and(l1, l2), eq), fo, and_l(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos, and_l(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r, w)))))

def wf_3(+l1: Bool, +l2: Bool, +eq: Bool, +fo: Bool, +pos: Bool, -r: Bool, +w: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r) == True{} : Bool}) -> {eq == True{} : Bool}:
  and_r(Bool.and(l1, l2), eq, and_l(Bool.and(Bool.and(l1, l2), eq), fo, and_l(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos, and_l(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r, w))))

def wf_r(+l1: Bool, +l2: Bool, +eq: Bool, +fo: Bool, +pos: Bool, -r: Bool, +w: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r) == True{} : Bool}) -> {r == True{} : Bool}:
  and_r(Bool.and(Bool.and(Bool.and(Bool.and(l1, l2), eq), fo), pos), r, w)

def wf_bound(s: List<&2, Xd.Hunk>, +f: Bool, +at1: Nat, +at2: Nat, +n1: Nat, +n2: Nat, +w: {Spec.wf(s, f, at1, at2, n1, n2) == True{} : Bool}) -> {Bool.and(Nat.is_le(at1, n1), Nat.is_le(at2, n2)) == True{} : Bool}:
  match s:
    case Nil{}:
      and_l(Bool.and(Nat.is_le(at1, n1), Nat.is_le(at2, n2)), Nat.is_eq(Nat.sub(n1, at1), Nat.sub(n2, at2)), w)
    case Xd.Hunk{+h1, +h2, +c1, +c2} <> +t:
      +ih = {wf_bound(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), n1, n2, wf_r(Nat.is_le(at1, h1), Nat.is_le(at2, h2), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2)), Bool.or(f, Nat.is_lt(at1, h1)), Nat.is_le(1n, Nat.add(c1, c2)), Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), n1, n2), w)) : {Bool.and(Nat.is_le(Nat.add(h1, c1), n1), Nat.is_le(Nat.add(h2, c2), n2)) == True{} : Bool}}
      and_mk(Nat.is_le(at1, n1), Nat.is_le(at2, n2),
        le_trans(at1, h1, n1, wf_1(Nat.is_le(at1, h1), Nat.is_le(at2, h2), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2)), Bool.or(f, Nat.is_lt(at1, h1)), Nat.is_le(1n, Nat.add(c1, c2)), Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), n1, n2), w), le_add_left(h1, c1, n1, and_l(Nat.is_le(Nat.add(h1, c1), n1), Nat.is_le(Nat.add(h2, c2), n2), ih))),
        le_trans(at2, h2, n2, wf_2(Nat.is_le(at1, h1), Nat.is_le(at2, h2), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2)), Bool.or(f, Nat.is_lt(at1, h1)), Nat.is_le(1n, Nat.add(c1, c2)), Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), n1, n2), w), le_add_left(h2, c2, n2, and_r(Nat.is_le(Nat.add(h1, c1), n1), Nat.is_le(Nat.add(h2, c2), n2), ih))))

def drop_app1(+new: List<&2, Nat>, +R: List<&2, Nat>) -> {List.drop(&2, Nat, List.append(&2, Nat, new, R), List.length(&2, Nat, new)) == R : List<&2, Nat>}:
  match new:
    case Nil{}:
      drop0(R)
    case _ <> +t:
      drop_app1(t, R)

def drop_app2(+T: List<&2, Nat>, +new: List<&2, Nat>, +R: List<&2, Nat>) -> {List.drop(&2, Nat, List.append(&2, Nat, T, List.append(&2, Nat, new, R)), Nat.add(List.length(&2, Nat, T), List.length(&2, Nat, new))) == R : List<&2, Nat>}:
  match T:
    case Nil{}:
      drop_app1(new, R)
    case _ <> +t:
      drop_app2(t, new, R)

def h_pv(+X: List<&2, Step>, +A2: List<&2, Nat>, +B2: List<&2, Nat>, +R: List<&2, Nat>, e: {B2 == R : List<&2, Nat>}, h: {pv(X, A2, B2) == True{} : Bool}) -> {pv(X, A2, R) == True{} : Bool}:
  %e : {pv(X, A2, _) == True{} : Bool}
  h


def h_step(+h1: Nat, +h2: Nat, +c1: Nat, +c2: Nat, +t: List<&2, Xd.Hunk>, +at1: Nat, +at2: Nat, +n1: Nat, +n2: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +X: List<&2, Step>,
  +l1: {Nat.is_le(at1, h1) == True{} : Bool}, +l2: {Nat.is_le(at2, h2) == True{} : Bool}, +eg: {Nat.sub(h1, at1) == Nat.sub(h2, at2) : Nat},
  +b1: {Nat.is_le(Nat.add(h1, c1), n1) == True{} : Bool}, +b2: {Nat.is_le(Nat.add(h2, c2), n2) == True{} : Bool},
  +ap: {Ap(Nat.sub(h1, at1), Nat.sub(h2, at2), t, h1, h2, c1, c2, A, B) == B : List<&2, Nat>}, +la: {List.length(&2, Nat, A) == Nat.sub(n1, at1) : Nat}, +lb: {List.length(&2, Nat, B) == Nat.sub(n2, at2) : Nat},
  ih: {Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))) == List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2)) : List<&2, Nat>} -> {List.length(&2, Nat, List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1))) == Nat.sub(n1, Nat.add(h1, c1)) : Nat} -> {List.length(&2, Nat, List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))) == Nat.sub(n2, Nat.add(h2, c2)) : Nat} -> {pv(X, List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))) == True{} : Bool}) ->
  {pv(reps(Nat.sub(h1, at1), SM{}, reps(c1, SD{}, reps(c2, SI{}, X))), A, B) == True{} : Bool}:
  +bdA = {cast_right(Nat.add(Nat.sub(h1, at1), c1), List.length(&2, Nat, A), Nat.sub(n1, at1), sy(Nat, List.length(&2, Nat, A), Nat.sub(n1, at1), la), le_bound(at1, h1, n1, c1, l1, b1)) : {Nat.is_le(Nat.add(Nat.sub(h1, at1), c1), List.length(&2, Nat, A)) == True{} : Bool}}
  +bdB = {cast_right(Nat.add(Nat.sub(h2, at2), c2), List.length(&2, Nat, B), Nat.sub(n2, at2), sy(Nat, List.length(&2, Nat, B), Nat.sub(n2, at2), lb), le_bound(at2, h2, n2, c2, l2, b2)) : {Nat.is_le(Nat.add(Nat.sub(h2, at2), c2), List.length(&2, Nat, B)) == True{} : Bool}}
  +lenT = {take_len(A, Nat.sub(h1, at1), le_add_left(Nat.sub(h1, at1), c1, List.length(&2, Nat, A), bdA)) : {List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))) == Nat.sub(h1, at1) : Nat}}
  +lenD = {take_len(List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1, cast_right(c1, List.length(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1))), Nat.sub(List.length(&2, Nat, A), Nat.sub(h1, at1)), sy(Nat, List.length(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1))), Nat.sub(List.length(&2, Nat, A), Nat.sub(h1, at1)), drop_len(A, Nat.sub(h1, at1))), sub_le_r(Nat.sub(h1, at1), c1, List.length(&2, Nat, A), bdA))) : {List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1)) == c1 : Nat}}
  +lenN = {take_len(List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2, cast_right(c2, List.length(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2))), Nat.sub(List.length(&2, Nat, B), Nat.sub(h2, at2)), sy(Nat, List.length(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2))), Nat.sub(List.length(&2, Nat, B), Nat.sub(h2, at2)), drop_len(B, Nat.sub(h2, at2))), sub_le_r(Nat.sub(h2, at2), c2, List.length(&2, Nat, B), bdB))) : {List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2)) == c2 : Nat}}
  +eB = {sy(List<&2, Nat>, List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))))), B, ap) : {B == List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))))) : List<&2, Nat>}}
  +eK = {Equal.trans(Nat, Nat.add(Nat.sub(h2, at2), c2), Nat.add(List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), c2), Nat.add(List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2))),
      Equal.cong(Nat, Nat, z => Nat.add(z, c2), Nat.sub(h2, at2), List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), sy(Nat, List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), Nat.sub(h2, at2), Equal.trans(Nat, List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), Nat.sub(h1, at1), Nat.sub(h2, at2), lenT, eg))),
      Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), z), c2, List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2)), sy(Nat, List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2)), c2, lenN))) : {Nat.add(Nat.sub(h2, at2), c2) == Nat.add(List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2))) : Nat}}
  +eR = {Equal.trans(List<&2, Nat>, List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2)), List.drop(&2, Nat, List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))))), Nat.add(Nat.sub(h2, at2), c2)), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))),
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.drop(&2, Nat, z, Nat.add(Nat.sub(h2, at2), c2)), B, List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))))), eB),
      Equal.trans(List<&2, Nat>, List.drop(&2, Nat, List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))))), Nat.add(Nat.sub(h2, at2), c2)), List.drop(&2, Nat, List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))))), Nat.add(List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2)))), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))),
        Equal.cong(Nat, List<&2, Nat>, z => List.drop(&2, Nat, List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))))), z), Nat.add(Nat.sub(h2, at2), c2), Nat.add(List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2))), eK),
        drop_app2(List.take(&2, Nat, A, Nat.sub(h1, at1)), List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2)))))) : {List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2)) == Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))) : List<&2, Nat>}}
  +eA = {Equal.trans(List<&2, Nat>, A, List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.drop(&2, Nat, A, Nat.sub(h1, at1))), List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)))),
      sy(List<&2, Nat>, List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.drop(&2, Nat, A, Nat.sub(h1, at1))), A, take_drop(A, Nat.sub(h1, at1))),
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), z), List.drop(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1))),
        Equal.trans(List<&2, Nat>, List.drop(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1), List.drop(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1))),
          sy(List<&2, Nat>, List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1), List.drop(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1)), List.drop(&2, Nat, A, Nat.sub(h1, at1)), take_drop(List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1)),
          Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1), z), List.drop(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), drop_drop(A, Nat.sub(h1, at1), c1))))) : {A == List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)))) : List<&2, Nat>}}
  +pvB = {ih(sy(List<&2, Nat>, List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2)), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))), eR),
      Equal.trans(Nat, List.length(&2, Nat, List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1))), Nat.sub(List.length(&2, Nat, A), Nat.add(Nat.sub(h1, at1), c1)), Nat.sub(n1, Nat.add(h1, c1)), drop_len(A, Nat.add(Nat.sub(h1, at1), c1)),
        Equal.trans(Nat, Nat.sub(List.length(&2, Nat, A), Nat.add(Nat.sub(h1, at1), c1)), Nat.sub(Nat.sub(n1, at1), Nat.add(Nat.sub(h1, at1), c1)), Nat.sub(n1, Nat.add(h1, c1)),
          Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(Nat.sub(h1, at1), c1)), List.length(&2, Nat, A), Nat.sub(n1, at1), la),
          sub_sub(at1, h1, n1, c1, l1))),
      Equal.trans(Nat, List.length(&2, Nat, List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))), Nat.sub(List.length(&2, Nat, B), Nat.add(Nat.sub(h2, at2), c2)), Nat.sub(n2, Nat.add(h2, c2)), drop_len(B, Nat.add(Nat.sub(h2, at2), c2)),
        Equal.trans(Nat, Nat.sub(List.length(&2, Nat, B), Nat.add(Nat.sub(h2, at2), c2)), Nat.sub(Nat.sub(n2, at2), Nat.add(Nat.sub(h2, at2), c2)), Nat.sub(n2, Nat.add(h2, c2)),
          Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(Nat.sub(h2, at2), c2)), List.length(&2, Nat, B), Nat.sub(n2, at2), lb),
          sub_sub(at2, h2, n2, c2, l2)))) : {pv(X, List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))) == True{} : Bool}}
  %lenT : {pv(reps(_, SM{}, reps(c1, SD{}, reps(c2, SI{}, X))), A, B) == True{} : Bool}
  %lenD : {pv(reps(List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), SM{}, reps(_, SD{}, reps(c2, SI{}, X))), A, B) == True{} : Bool}
  %lenN : {pv(reps(List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), SM{}, reps(List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1)), SD{}, reps(_, SI{}, X))), A, B) == True{} : Bool}
  %sy(List<&2, Nat>, A, List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)))), eA) : {pv(reps(List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), SM{}, reps(List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1)), SD{}, reps(List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2)), SI{}, X))), _, B) == True{} : Bool}
  %ap : {pv(reps(List.length(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1))), SM{}, reps(List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1)), SD{}, reps(List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2)), SI{}, X))), List.append(&2, Nat, List.take(&2, Nat, A, Nat.sub(h1, at1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)))), _) == True{} : Bool}
  pv_gap(List.take(&2, Nat, A, Nat.sub(h1, at1)), reps(List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1)), SD{}, reps(List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2)), SI{}, X)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1))), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2)))),
    pv_del(List.take(&2, Nat, List.drop(&2, Nat, A, Nat.sub(h1, at1)), c1), reps(List.length(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2)), SI{}, X), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), List.append(&2, Nat, List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2)))),
      pv_ins(List.take(&2, Nat, List.drop(&2, Nat, B, Nat.sub(h2, at2)), c2), X, List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))), h_pv(X, List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2)), Spec.apply(t, Nat.add(h1, c1), List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), Nat.add(h2, c2), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2))), eR, pvB))))


def s2p_ok(s: List<&2, Xd.Hunk>, +f: Bool, +at1: Nat, +at2: Nat, +n1: Nat, +n2: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +w: {Spec.wf(s, f, at1, at2, n1, n2) == True{} : Bool},
  +ap: {Spec.apply(s, at1, A, at2, B) == B : List<&2, Nat>}, +la: {List.length(&2, Nat, A) == Nat.sub(n1, at1) : Nat}, +lb: {List.length(&2, Nat, B) == Nat.sub(n2, at2) : Nat}) ->
  {pv(s2p(s, at1, at2, n1), A, B) == True{} : Bool}:
  match s:
    case Nil{}:
      %la : {pv(reps(_, SM{}, Nil{}), A, B) == True{} : Bool}
      %ap : {pv(reps(List.length(&2, Nat, A), SM{}, Nil{}), A, _) == True{} : Bool}
      pv_self(A)
    case Xd.Hunk{+h1, +h2, +c1, +c2} <> +t:
      +bd = {wf_bound(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), n1, n2, wf_r(Nat.is_le(at1, h1), Nat.is_le(at2, h2), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2)), Bool.or(f, Nat.is_lt(at1, h1)), Nat.is_le(1n, Nat.add(c1, c2)), Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), n1, n2), w)) : {Bool.and(Nat.is_le(Nat.add(h1, c1), n1), Nat.is_le(Nat.add(h2, c2), n2)) == True{} : Bool}}
      h_step(h1, h2, c1, c2, t, at1, at2, n1, n2, A, B, s2p(t, Nat.add(h1, c1), Nat.add(h2, c2), n1),
        wf_1(Nat.is_le(at1, h1), Nat.is_le(at2, h2), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2)), Bool.or(f, Nat.is_lt(at1, h1)), Nat.is_le(1n, Nat.add(c1, c2)), Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), n1, n2), w), wf_2(Nat.is_le(at1, h1), Nat.is_le(at2, h2), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2)), Bool.or(f, Nat.is_lt(at1, h1)), Nat.is_le(1n, Nat.add(c1, c2)), Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), n1, n2), w), nat_eq(Nat.sub(h1, at1), Nat.sub(h2, at2), wf_3(Nat.is_le(at1, h1), Nat.is_le(at2, h2), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2)), Bool.or(f, Nat.is_lt(at1, h1)), Nat.is_le(1n, Nat.add(c1, c2)), Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), n1, n2), w)),
        and_l(Nat.is_le(Nat.add(h1, c1), n1), Nat.is_le(Nat.add(h2, c2), n2), bd), and_r(Nat.is_le(Nat.add(h1, c1), n1), Nat.is_le(Nat.add(h2, c2), n2), bd),
        ap, la, lb,
        ap2 => la2 => lb2 => s2p_ok(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), n1, n2, List.drop(&2, Nat, A, Nat.add(Nat.sub(h1, at1), c1)), List.drop(&2, Nat, B, Nat.add(Nat.sub(h2, at2), c2)), wf_r(Nat.is_le(at1, h1), Nat.is_le(at2, h2), Nat.is_eq(Nat.sub(h1, at1), Nat.sub(h2, at2)), Bool.or(f, Nat.is_lt(at1, h1)), Nat.is_le(1n, Nat.add(c1, c2)), Spec.wf(t, False{}, Nat.add(h1, c1), Nat.add(h2, c2), n1, n2), w), ap2, la2, lb2))

def min_go(+ind: Bool, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +s: List<&2, Xd.Hunk>, +w: {Spec.wf(s, True{}, 0n, 0n, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == True{} : Bool}, +ap: {Spec.apply(s, 0n, Spec.ids(a), 0n, Spec.ids(b)) == Spec.ids(b) : List<&2, Nat>},
  lb: PLB(ch(Xd.compare(True{}, a, b)), Spec.ids(a), Spec.ids(b))) ->
  {Nat.is_le(Spec.cost(Xd.diff(Xd.Flags{True{}, ind}, a, b)), Spec.cost(s)) == True{} : Bool}:
  +q = s2p(s, 0n, 0n, List.length(&2, Xd.Rec, a))
  +la = {Equal.trans(Nat, List.length(&2, Nat, Spec.ids(a)), List.length(&2, Xd.Rec, a), Nat.sub(List.length(&2, Xd.Rec, a), 0n), ids_len(a), sy(Nat, Nat.sub(List.length(&2, Xd.Rec, a), 0n), List.length(&2, Xd.Rec, a), sub_zero(List.length(&2, Xd.Rec, a)))) : {List.length(&2, Nat, Spec.ids(a)) == Nat.sub(List.length(&2, Xd.Rec, a), 0n) : Nat}}
  +lbn = {Equal.trans(Nat, List.length(&2, Nat, Spec.ids(b)), List.length(&2, Xd.Rec, b), Nat.sub(List.length(&2, Xd.Rec, b), 0n), ids_len(b), sy(Nat, Nat.sub(List.length(&2, Xd.Rec, b), 0n), List.length(&2, Xd.Rec, b), sub_zero(List.length(&2, Xd.Rec, b)))) : {List.length(&2, Nat, Spec.ids(b)) == Nat.sub(List.length(&2, Xd.Rec, b), 0n) : Nat}}
  %sy(Nat, Spec.cost(Xd.diff(Xd.Flags{True{}, ind}, a, b)), ch(Xd.compare(True{}, a, b)), v_c(Xd.diff(Xd.Flags{True{}, ind}, a, b), a, b, ch(Xd.compare(True{}, a, b)), dvalid(Xd.Flags{True{}, ind}, a, b))) : {Nat.is_le(_, Spec.cost(s)) == True{} : Bool}
  %s2p_cost(s, 0n, 0n, List.length(&2, Xd.Rec, a)) : {Nat.is_le(ch(Xd.compare(True{}, a, b)), _) == True{} : Bool}
  lb(q, s2p_ok(s, True{}, 0n, 0n, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b), Spec.ids(a), Spec.ids(b), w, ap, la, lbn))

def min_lb(+ind: Bool, +a: List<&2, Xd.Rec>, +b: List<&2, Xd.Rec>, +s: List<&2, Xd.Hunk>, v: Spec.Valid(s, a, b), lb: PLB(ch(Xd.compare(True{}, a, b)), Spec.ids(a), Spec.ids(b))) ->
  {Nat.is_le(Spec.cost(Xd.diff(Xd.Flags{True{}, ind}, a, b)), Spec.cost(s)) == True{} : Bool}:
  match v:
    case (w, ap):
      min_go(ind, a, b, s, w, ap, lb)

# Stage 2: a shared head or tail keeps the lower bound
# ----------------------------------------------------

def db(q: List<&2, Step>) -> List<&2, Step>:
  match q:
    case Nil{}:
      Nil{}
    case SD{} <> t:
      SD{} <> db(t)
    case SI{} <> t:
      t
    case SM{} <> t:
      SD{} <> t

def da(q: List<&2, Step>) -> List<&2, Step>:
  match q:
    case Nil{}:
      Nil{}
    case SD{} <> t:
      t
    case SI{} <> t:
      SI{} <> da(t)
    case SM{} <> t:
      SI{} <> t

def db_v(+q: List<&2, Step>, +a: List<&2, Nat>, +x: Nat, +b: List<&2, Nat>, +e: {pv(q, a, x <> b) == True{} : Bool}) -> {pv(db(q), a, b) == True{} : Bool}:
  match q a:
    case Nil{} Nil{}:
      ex_ft({pv(Nil{}, Nil{}, b) == True{} : Bool}, e)
    case Nil{} _ <> _:
      ex_ft({pv(Nil{}, a, b) == True{} : Bool}, e)
    case SD{} <> _ Nil{}:
      ex_ft({pv(db(q), Nil{}, b) == True{} : Bool}, e)
    case SD{} <> +t _ <> +r:
      db_v(t, r, x, b, e)
    case SI{} <> _ _:
      e
    case SM{} <> _ Nil{}:
      ex_ft({pv(db(q), Nil{}, b) == True{} : Bool}, e)
    case SM{} <> +t +y <> +r:
      and_r(Nat.is_eq(y, x), pv(t, r, b), e)

def da_v(+q: List<&2, Step>, +x: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>, +e: {pv(q, x <> a, b) == True{} : Bool}) -> {pv(da(q), a, b) == True{} : Bool}:
  match q b:
    case Nil{} Nil{}:
      ex_ft({pv(Nil{}, a, Nil{}) == True{} : Bool}, e)
    case Nil{} _ <> _:
      ex_ft({pv(Nil{}, a, b) == True{} : Bool}, e)
    case SD{} <> _ _:
      e
    case SI{} <> _ Nil{}:
      ex_ft({pv(da(q), a, Nil{}) == True{} : Bool}, e)
    case SI{} <> +t _ <> +r:
      da_v(t, x, a, r, e)
    case SM{} <> _ Nil{}:
      ex_ft({pv(da(q), a, Nil{}) == True{} : Bool}, e)
    case SM{} <> +t +y <> +r:
      and_r(Nat.is_eq(x, y), pv(t, a, r), e)

def db_c(+q: List<&2, Step>) -> {Nat.is_le(pc(db(q)), 1n+pc(q)) == True{} : Bool}:
  match q:
    case Nil{}:
      {==}
    case SD{} <> +t:
      db_c(t)
    case SI{} <> +t:
      le_step(pc(t), 1n+pc(t), le_succ(pc(t)))
    case SM{} <> +t:
      le_refl(pc(t))

def da_c(+q: List<&2, Step>) -> {Nat.is_le(pc(da(q)), 1n+pc(q)) == True{} : Bool}:
  match q:
    case Nil{}:
      {==}
    case SD{} <> +t:
      le_step(pc(t), 1n+pc(t), le_succ(pc(t)))
    case SI{} <> +t:
      da_c(t)
    case SM{} <> +t:
      le_refl(pc(t))

def hdp(q: List<&2, Step>) -> List<&2, Step>:
  match q:
    case Nil{}:
      Nil{}
    case SM{} <> t:
      t
    case SD{} <> t:
      db(t)
    case SI{} <> t:
      da(t)

def hdp_v(+q: List<&2, Step>, +x: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>, +e: {pv(q, x <> a, x <> b) == True{} : Bool}) -> {pv(hdp(q), a, b) == True{} : Bool}:
  match q:
    case Nil{}:
      ex_ft({pv(Nil{}, a, b) == True{} : Bool}, e)
    case SM{} <> +t:
      and_r(Nat.is_eq(x, x), pv(t, a, b), e)
    case SD{} <> +t:
      db_v(t, a, x, b, e)
    case SI{} <> +t:
      da_v(t, x, a, b, e)

def hdp_c(+q: List<&2, Step>) -> {Nat.is_le(pc(hdp(q)), pc(q)) == True{} : Bool}:
  match q:
    case Nil{}:
      {==}
    case SM{} <> +t:
      le_refl(pc(t))
    case SD{} <> +t:
      db_c(t)
    case SI{} <> +t:
      da_c(t)

def lb_head(+c: Nat, +x: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>, lb: PLB(c, a, b)) -> PLB(c, x <> a, x <> b):
  +q => +v => le_trans(c, pc(hdp(q)), pc(q), lb(hdp(q), hdp_v(q, x, a, b, v)), hdp_c(q))

def lb_pre(+P: List<&2, Nat>, +c: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>, lb: PLB(c, a, b)) -> PLB(c, List.append(&2, Nat, P, a), List.append(&2, Nat, P, b)):
  match P:
    case Nil{}:
      lb
    case +x <> +t:
      lb_head(c, x, List.append(&2, Nat, t, a), List.append(&2, Nat, t, b), lb_pre(t, c, a, b, lb))

def pv_app(+p1: List<&2, Step>, +p2: List<&2, Step>, +a1: List<&2, Nat>, +a2: List<&2, Nat>, +b1: List<&2, Nat>, +b2: List<&2, Nat>, +e1: {pv(p1, a1, b1) == True{} : Bool}, e2: {pv(p2, a2, b2) == True{} : Bool}) ->
  {pv(List.append(&2, Step, p1, p2), List.append(&2, Nat, a1, a2), List.append(&2, Nat, b1, b2)) == True{} : Bool}:
  match p1 a1 b1:
    case Nil{} Nil{} Nil{}:
      e2
    case Nil{} Nil{} _ <> _:
      ex_ft({pv(p2, a2, List.append(&2, Nat, b1, b2)) == True{} : Bool}, e1)
    case Nil{} _ <> _ _:
      ex_ft({pv(p2, List.append(&2, Nat, a1, a2), List.append(&2, Nat, b1, b2)) == True{} : Bool}, e1)
    case SD{} <> _ Nil{} _:
      ex_ft({pv(List.append(&2, Step, p1, p2), a2, List.append(&2, Nat, b1, b2)) == True{} : Bool}, e1)
    case SD{} <> +t _ <> +a _:
      pv_app(t, p2, a, a2, b1, b2, e1, e2)
    case SI{} <> _ _ Nil{}:
      ex_ft({pv(List.append(&2, Step, p1, p2), List.append(&2, Nat, a1, a2), b2) == True{} : Bool}, e1)
    case SI{} <> +t _ _ <> +b:
      pv_app(t, p2, a1, a2, b, b2, e1, e2)
    case SM{} <> _ Nil{} _:
      ex_ft({pv(List.append(&2, Step, p1, p2), a2, List.append(&2, Nat, b1, b2)) == True{} : Bool}, e1)
    case SM{} <> _ _ <> _ Nil{}:
      ex_ft({pv(List.append(&2, Step, p1, p2), List.append(&2, Nat, a1, a2), b2) == True{} : Bool}, e1)
    case SM{} <> +t +x <> +a +y <> +b:
      and_mk(Nat.is_eq(x, y), pv(List.append(&2, Step, t, p2), List.append(&2, Nat, a, a2), List.append(&2, Nat, b, b2)), and_l(Nat.is_eq(x, y), pv(t, a, b), e1), pv_app(t, p2, a, a2, b, b2, and_r(Nat.is_eq(x, y), pv(t, a, b), e1), e2))

def pc_app(+p1: List<&2, Step>, +p2: List<&2, Step>) -> {pc(List.append(&2, Step, p1, p2)) == Nat.add(pc(p1), pc(p2)) : Nat}:
  match p1:
    case Nil{}:
      {==}
    case SD{} <> +t:
      Equal.cong(Nat, Nat, z => 1n+z, pc(List.append(&2, Step, t, p2)), Nat.add(pc(t), pc(p2)), pc_app(t, p2))
    case SI{} <> +t:
      Equal.cong(Nat, Nat, z => 1n+z, pc(List.append(&2, Step, t, p2)), Nat.add(pc(t), pc(p2)), pc_app(t, p2))
    case SM{} <> +t:
      pc_app(t, p2)

def prev(q: List<&2, Step>) -> List<&2, Step>:
  match q:
    case Nil{}:
      Nil{}
    case h <> t:
      List.append(&2, Step, prev(t), [h])

def rev_cons(+x: Nat, +a: List<&2, Nat>) -> {List.append(&2, Nat, List.reverse(&2, Nat, a), [x]) == List.reverse(&2, Nat, x <> a) : List<&2, Nat>}:
  sy(List<&2, Nat>, List.reverse(&2, Nat, x <> a), List.append(&2, Nat, List.reverse(&2, Nat, a), [x]), rev_go(a, [x]))

def rev_nil_r(+A: List<&2, Nat>) -> {List.append(&2, Nat, List.reverse(&2, Nat, A), Nil{}) == List.reverse(&2, Nat, A) : List<&2, Nat>}:
  app_nil(&2, Nat, List.reverse(&2, Nat, A))

def pv_rev(+q: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>, +e: {pv(q, A, B) == True{} : Bool}) -> {pv(prev(q), List.reverse(&2, Nat, A), List.reverse(&2, Nat, B)) == True{} : Bool}:
  match q A B:
    case Nil{} Nil{} Nil{}:
      {==}
    case Nil{} Nil{} _ <> _:
      ex_ft({pv(prev(Nil{}), List.reverse(&2, Nat, Nil{}), List.reverse(&2, Nat, B)) == True{} : Bool}, e)
    case Nil{} _ <> _ _:
      ex_ft({pv(prev(Nil{}), List.reverse(&2, Nat, A), List.reverse(&2, Nat, B)) == True{} : Bool}, e)
    case SD{} <> _ Nil{} _:
      ex_ft({pv(prev(q), List.reverse(&2, Nat, Nil{}), List.reverse(&2, Nat, B)) == True{} : Bool}, e)
    case SD{} <> +t +x <> +a _:
      %rev_cons(x, a) : {pv(List.append(&2, Step, prev(t), [SD{}]), _, List.reverse(&2, Nat, B)) == True{} : Bool}
      %rev_nil_r(B) : {pv(List.append(&2, Step, prev(t), [SD{}]), List.append(&2, Nat, List.reverse(&2, Nat, a), [x]), _) == True{} : Bool}
      pv_app(prev(t), [SD{}], List.reverse(&2, Nat, a), [x], List.reverse(&2, Nat, B), Nil{}, pv_rev(t, a, B, e), {==})
    case SI{} <> _ _ Nil{}:
      ex_ft({pv(prev(q), List.reverse(&2, Nat, A), List.reverse(&2, Nat, Nil{})) == True{} : Bool}, e)
    case SI{} <> +t _ +y <> +b:
      %rev_nil_r(A) : {pv(List.append(&2, Step, prev(t), [SI{}]), _, List.reverse(&2, Nat, B)) == True{} : Bool}
      %rev_cons(y, b) : {pv(List.append(&2, Step, prev(t), [SI{}]), List.append(&2, Nat, List.reverse(&2, Nat, A), Nil{}), _) == True{} : Bool}
      pv_app(prev(t), [SI{}], List.reverse(&2, Nat, A), Nil{}, List.reverse(&2, Nat, b), [y], pv_rev(t, A, b, e), {==})
    case SM{} <> _ Nil{} _:
      ex_ft({pv(prev(q), List.reverse(&2, Nat, Nil{}), List.reverse(&2, Nat, B)) == True{} : Bool}, e)
    case SM{} <> _ _ <> _ Nil{}:
      ex_ft({pv(prev(q), List.reverse(&2, Nat, A), List.reverse(&2, Nat, Nil{})) == True{} : Bool}, e)
    case SM{} <> +t +x <> +a +y <> +b:
      %rev_cons(x, a) : {pv(List.append(&2, Step, prev(t), [SM{}]), _, List.reverse(&2, Nat, B)) == True{} : Bool}
      %rev_cons(y, b) : {pv(List.append(&2, Step, prev(t), [SM{}]), List.append(&2, Nat, List.reverse(&2, Nat, a), [x]), _) == True{} : Bool}
      pv_app(prev(t), [SM{}], List.reverse(&2, Nat, a), [x], List.reverse(&2, Nat, b), [y], pv_rev(t, a, b, and_r(Nat.is_eq(x, y), pv(t, a, b), e)), and_mk(Nat.is_eq(x, y), True{}, and_l(Nat.is_eq(x, y), pv(t, a, b), e), {==}))

def pc_rev(+q: List<&2, Step>) -> {pc(prev(q)) == pc(q) : Nat}:
  match q:
    case Nil{}:
      {==}
    case SD{} <> +t:
      Equal.trans(Nat, pc(List.append(&2, Step, prev(t), [SD{}])), Nat.add(pc(prev(t)), 1n), 1n+pc(t), pc_app(prev(t), [SD{}]),
        Equal.trans(Nat, Nat.add(pc(prev(t)), 1n), 1n+pc(prev(t)), 1n+pc(t), add1(pc(prev(t))), Equal.cong(Nat, Nat, z => 1n+z, pc(prev(t)), pc(t), pc_rev(t))))
    case SI{} <> +t:
      Equal.trans(Nat, pc(List.append(&2, Step, prev(t), [SI{}])), Nat.add(pc(prev(t)), 1n), 1n+pc(t), pc_app(prev(t), [SI{}]),
        Equal.trans(Nat, Nat.add(pc(prev(t)), 1n), 1n+pc(prev(t)), 1n+pc(t), add1(pc(prev(t))), Equal.cong(Nat, Nat, z => 1n+z, pc(prev(t)), pc(t), pc_rev(t))))
    case SM{} <> +t:
      Equal.trans(Nat, pc(List.append(&2, Step, prev(t), [SM{}])), Nat.add(pc(prev(t)), 0n), pc(t), pc_app(prev(t), [SM{}]),
        Equal.trans(Nat, Nat.add(pc(prev(t)), 0n), pc(prev(t)), pc(t), add_zero(pc(prev(t))), pc_rev(t)))

def pv_rr(+q: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>, +v: {pv(q, List.reverse(&2, Nat, A), List.reverse(&2, Nat, B)) == True{} : Bool}) -> {pv(prev(q), A, B) == True{} : Bool}:
  %rev_rev(A) : {pv(prev(q), _, B) == True{} : Bool}
  %rev_rev(B) : {pv(prev(q), List.reverse(&2, Nat, List.reverse(&2, Nat, A)), _) == True{} : Bool}
  pv_rev(q, List.reverse(&2, Nat, A), List.reverse(&2, Nat, B), v)

def lb_rev_go(+c: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +q: List<&2, Step>, lb: PLB(c, A, B), +v: {pv(q, List.reverse(&2, Nat, A), List.reverse(&2, Nat, B)) == True{} : Bool}) -> {Nat.is_le(c, pc(q)) == True{} : Bool}:
  %pc_rev(q) : {Nat.is_le(c, _) == True{} : Bool}
  lb(prev(q), pv_rr(q, A, B, v))

def lb_rev(+c: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, lb: PLB(c, A, B)) -> PLB(c, List.reverse(&2, Nat, A), List.reverse(&2, Nat, B)):
  +q => +v => lb_rev_go(c, A, B, q, lb, v)

def rev_mir(+a: List<&2, Nat>, +Q: List<&2, Nat>) -> {List.reverse(&2, Nat, List.append(&2, Nat, List.reverse(&2, Nat, Q), List.reverse(&2, Nat, a))) == List.append(&2, Nat, a, Q) : List<&2, Nat>}:
  Equal.trans(List<&2, Nat>, List.reverse(&2, Nat, List.append(&2, Nat, List.reverse(&2, Nat, Q), List.reverse(&2, Nat, a))), List.append(&2, Nat, List.reverse(&2, Nat, List.reverse(&2, Nat, a)), List.reverse(&2, Nat, List.reverse(&2, Nat, Q))), List.append(&2, Nat, a, Q),
    rev_app(List.reverse(&2, Nat, Q), List.reverse(&2, Nat, a)),
    app_cong2(List.reverse(&2, Nat, List.reverse(&2, Nat, a)), a, List.reverse(&2, Nat, List.reverse(&2, Nat, Q)), Q, rev_rev(a), rev_rev(Q)))

def lb_post(+Q: List<&2, Nat>, +c: Nat, +a: List<&2, Nat>, +b: List<&2, Nat>, lb: PLB(c, a, b)) -> PLB(c, List.append(&2, Nat, a, Q), List.append(&2, Nat, b, Q)):
  %rev_mir(a, Q) : PLB(c, _, List.append(&2, Nat, b, Q))
  %rev_mir(b, Q) : PLB(c, List.reverse(&2, Nat, List.append(&2, Nat, List.reverse(&2, Nat, Q), List.reverse(&2, Nat, a))), _)
  lb_rev(c, List.append(&2, Nat, List.reverse(&2, Nat, Q), List.reverse(&2, Nat, a)), List.append(&2, Nat, List.reverse(&2, Nat, Q), List.reverse(&2, Nat, b)), lb_pre(List.reverse(&2, Nat, Q), c, List.reverse(&2, Nat, a), List.reverse(&2, Nat, b), lb_rev(c, a, b, lb)))

# a shared prefix P and a shared suffix Q keep the bound of the box
def lb_wrap(+P: List<&2, Nat>, +Q: List<&2, Nat>, +c: Nat, +m1: List<&2, Nat>, +m2: List<&2, Nat>, lb: PLB(c, m1, m2)) -> PLB(c, List.append(&2, Nat, P, List.append(&2, Nat, m1, Q)), List.append(&2, Nat, P, List.append(&2, Nat, m2, Q))):
  lb_pre(P, c, List.append(&2, Nat, m1, Q), List.append(&2, Nat, m2, Q), lb_post(Q, c, m1, m2, lb))

def ins_cost(+q: List<&2, Step>, +b: List<&2, Nat>, +e: {pv(q, Nil{}, b) == True{} : Bool}) -> {Nat.is_le(List.length(&2, Nat, b), pc(q)) == True{} : Bool}:
  match q b:
    case Nil{} Nil{}:
      {==}
    case Nil{} _ <> _:
      ex_ft({Nat.is_le(List.length(&2, Nat, b), pc(Nil{})) == True{} : Bool}, e)
    case SD{} <> _ _:
      ex_ft({Nat.is_le(List.length(&2, Nat, b), pc(q)) == True{} : Bool}, e)
    case SI{} <> _ Nil{}:
      ex_ft({Nat.is_le(List.length(&2, Nat, Nil{}), pc(q)) == True{} : Bool}, e)
    case SI{} <> +t _ <> +r:
      ins_cost(t, r, e)
    case SM{} <> _ _:
      ex_ft({Nat.is_le(List.length(&2, Nat, b), pc(q)) == True{} : Bool}, e)

def del_cost(+q: List<&2, Step>, +a: List<&2, Nat>, +e: {pv(q, a, Nil{}) == True{} : Bool}) -> {Nat.is_le(List.length(&2, Nat, a), pc(q)) == True{} : Bool}:
  match q a:
    case Nil{} Nil{}:
      {==}
    case Nil{} _ <> _:
      ex_ft({Nat.is_le(List.length(&2, Nat, a), pc(Nil{})) == True{} : Bool}, e)
    case SD{} <> _ Nil{}:
      ex_ft({Nat.is_le(List.length(&2, Nat, Nil{}), pc(q)) == True{} : Bool}, e)
    case SD{} <> +t _ <> +r:
      del_cost(t, r, e)
    case SI{} <> _ _:
      ex_ft({Nat.is_le(List.length(&2, Nat, a), pc(q)) == True{} : Bool}, e)
    case SM{} <> _ Nil{}:
      ex_ft({Nat.is_le(List.length(&2, Nat, Nil{}), pc(q)) == True{} : Bool}, e)
    case SM{} <> _ _ <> _:
      ex_ft({Nat.is_le(List.length(&2, Nat, a), pc(q)) == True{} : Bool}, e)

def lb_nil_l(+b: List<&2, Nat>) -> PLB(List.length(&2, Nat, b), Nil{}, b):
  +q => +v => ins_cost(q, b, v)

def lb_nil_r(+a: List<&2, Nat>) -> PLB(List.length(&2, Nat, a), a, Nil{}):
  +q => +v => del_cost(q, a, v)

# A cut at a point on a shortest path keeps the sum of the two boxes.
# Stages 3 and 4 must supply pf, pg and lbt from the overlap.
def lb_split(+c1: Nat, +c2: Nat, +a1: List<&2, Nat>, +b1: List<&2, Nat>, +a2: List<&2, Nat>, +b2: List<&2, Nat>, +A: List<&2, Nat>, +B: List<&2, Nat>, +pf: List<&2, Step>, +pg: List<&2, Step>, lb1: PLB(c1, a1, b1), lb2: PLB(c2, a2, b2),
  vf: {pv(pf, a1, b1) == True{} : Bool}, vg: {pv(pg, a2, b2) == True{} : Bool}, lbt: PLB(Nat.add(pc(pf), pc(pg)), A, B)) -> PLB(Nat.add(c1, c2), A, B):
  +q => +v => le_trans(Nat.add(c1, c2), Nat.add(pc(pf), pc(pg)), pc(q), le_mono(c1, pc(pf), c2, pc(pg), lb1(pf, vf), lb2(pg, vg)), lbt(q, v))

# joining two paths joins their costs
def path_join(+p1: List<&2, Step>, +p2: List<&2, Step>, +a1: List<&2, Nat>, +a2: List<&2, Nat>, +b1: List<&2, Nat>, +b2: List<&2, Nat>, +e1: {pv(p1, a1, b1) == True{} : Bool}, +e2: {pv(p2, a2, b2) == True{} : Bool}) ->
  {pv(List.append(&2, Step, p1, p2), List.append(&2, Nat, a1, a2), List.append(&2, Nat, b1, b2)) == True{} : Bool} & {pc(List.append(&2, Step, p1, p2)) == Nat.add(pc(p1), pc(p2)) : Nat}:
  (pv_app(p1, p2, a1, a2, b1, b2, e1, e2), pc_app(p1, p2))

# Stage 3 foundations: a forward snake is the longest matching segment
# --------------------------------------------------------------------
# sf_len removes only the accumulator from slide_f. sf_match describes
# the table entries it visits. The next lemmas do not assume a K-vector
# invariant or that a table read is inside a file.

def sf_eq(+ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +x: Nat, +y: Nat) -> Bool:
  Nat.is_eq(Xd.tree_get(ta, ha, x), Xd.tree_get(tb, hb, y))

def sf_len(r: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +x: Nat, +y: Nat, eq: Bool) -> Nat:
  match r eq:
    case 0n _:
      0n
    case 1n+p False{}:
      0n
    case 1n+p True{}:
      1n+sf_len(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n), sf_eq(ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)))

def sf_match(l: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +x: Nat, +y: Nat) -> Bool:
  match l:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(sf_eq(ta, ha, tb, hb, x, y), sf_match(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)))

def sf_acc(+r: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +x: Nat, +y: Nat, +k: Nat, eq: Bool) ->
  {Xd.slide_f(r, ta, ha, tb, hb, x, y, k, eq) == Nat.add(k, sf_len(r, ta, ha, tb, hb, x, y, eq)) : Nat}:
  match r eq:
    case 0n True{}:
      sy(Nat, Nat.add(k, 0n), k, add_zero(k))
    case 0n False{}:
      sy(Nat, Nat.add(k, 0n), k, add_zero(k))
    case 1n+p False{}:
      sy(Nat, Nat.add(k, 0n), k, add_zero(k))
    case 1n+p True{}:
      +l = sf_len(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n), sf_eq(ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)))
      Equal.trans(Nat, Xd.slide_f(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n), Nat.add(k, 1n), sf_eq(ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n))), Nat.add(Nat.add(k, 1n), l), Nat.add(k, 1n+l),
        sf_acc(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n), Nat.add(k, 1n), sf_eq(ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n))), add_one_left(k, l))

def sf_bound(r: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +x: Nat, +y: Nat, eq: Bool) ->
  {Nat.is_le(sf_len(r, ta, ha, tb, hb, x, y, eq), r) == True{} : Bool}:
  match r eq:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+p False{}:
      {==}
    case 1n+p True{}:
      sf_bound(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n), sf_eq(ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)))

def sf_matches(+r: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +x: Nat, +y: Nat, eq: Bool, he: {sf_eq(ta, ha, tb, hb, x, y) == eq : Bool}) ->
  {sf_match(sf_len(r, ta, ha, tb, hb, x, y, eq), ta, ha, tb, hb, x, y) == True{} : Bool}:
  match r eq:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+p False{}:
      {==}
    case 1n+p True{}:
      and_mk(sf_eq(ta, ha, tb, hb, x, y), sf_match(sf_len(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n), sf_eq(ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n))), ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)), he,
        sf_matches(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n), sf_eq(ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)), {==}))

# Any matching segment within the same fuel is no longer than slide_f.
def sf_greatest(+l: Nat, +r: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +x: Nat, +y: Nat, +eq: Bool,
  +he: {sf_eq(ta, ha, tb, hb, x, y) == eq : Bool}, h: {Nat.is_le(l, r) == True{} : Bool}, +v: {sf_match(l, ta, ha, tb, hb, x, y) == True{} : Bool}) ->
  {Nat.is_le(l, sf_len(r, ta, ha, tb, hb, x, y, eq)) == True{} : Bool}:
  match l r eq:
    case 0n _ _:
      le_zero(sf_len(r, ta, ha, tb, hb, x, y, eq))
    case 1n+p 0n _:
      ex_ft({Nat.is_le(1n+p, sf_len(0n, ta, ha, tb, hb, x, y, eq)) == True{} : Bool}, h)
    case 1n+p 1n+q False{}:
      ex_ft({Nat.is_le(1n+p, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, sf_eq(ta, ha, tb, hb, x, y), True{}, sy(Bool, sf_eq(ta, ha, tb, hb, x, y), False{}, he), and_l(sf_eq(ta, ha, tb, hb, x, y), sf_match(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)), v)))
    case 1n+p 1n+q True{}:
      sf_greatest(p, q, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n), sf_eq(ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)), {==}, h, and_r(sf_eq(ta, ha, tb, hb, x, y), sf_match(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)), v))

def sf_tail_bound(+i: Nat, +l: Nat, +n: Nat, h: {Nat.is_le(Nat.add(i, 1n+l), n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(i, 1n), l), n) == True{} : Bool}:
  cast_le(Nat.add(Nat.add(i, 1n), l), Nat.add(i, 1n+l), n, sy(Nat, Nat.add(Nat.add(i, 1n), l), Nat.add(i, 1n+l), add_one_left(i, l)), h)

def sf_head_bound(+i: Nat, +l: Nat, +n: Nat, h: {Nat.is_le(Nat.add(i, 1n+l), n) == True{} : Bool}) ->
  {Nat.is_lt(i, n) == True{} : Bool}:
  lt_of_le(i, n, cast_le(1n+i, Nat.add(i, 1n), n, add1(i), le_add_left(Nat.add(i, 1n), l, n, sf_tail_bound(i, l, n, h))))

def sf_segment(l: Nat, A: List<&2, Nat>, i: Nat) -> List<&2, Nat>:
  List.take(&2, Nat, List.drop(&2, Nat, A, i), l)

def sf_segment_step(+l: Nat, +A: List<&2, Nat>, +i: Nat, h: {Nat.is_lt(i, List.length(&2, Nat, A)) == True{} : Bool}) ->
  {sf_segment(1n+l, A, i) == nth(A, i) <> sf_segment(l, A, Nat.add(i, 1n)) : List<&2, Nat>}:
  %sy(List<&2, Nat>, List.drop(&2, Nat, A, i), nth(A, i) <> List.drop(&2, Nat, A, 1n+i), drop_cons(A, i, h)) : {List.take(&2, Nat, _, 1n+l) == nth(A, i) <> sf_segment(l, A, Nat.add(i, 1n)) : List<&2, Nat>}
  %sy(Nat, Nat.add(i, 1n), 1n+i, add1(i)) : {nth(A, i) <> List.take(&2, Nat, List.drop(&2, Nat, A, 1n+i), l) == nth(A, i) <> sf_segment(l, A, _) : List<&2, Nat>}
  {==}

def sf_segment_len(+l: Nat, +A: List<&2, Nat>, +i: Nat, h: {Nat.is_le(Nat.add(i, l), List.length(&2, Nat, A)) == True{} : Bool}) ->
  {List.length(&2, Nat, sf_segment(l, A, i)) == l : Nat}:
  take_len(List.drop(&2, Nat, A, i), l,
    cast_right(l, List.length(&2, Nat, List.drop(&2, Nat, A, i)), Nat.sub(List.length(&2, Nat, A), i), sy(Nat, List.length(&2, Nat, List.drop(&2, Nat, A, i)), Nat.sub(List.length(&2, Nat, A), i), drop_len(A, i)), sub_le_r(i, l, List.length(&2, Nat, A), h)))

# W is a reusable Data equality, so it can be used at every snake step.
def sf_lookup_eq(+ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +n: Nat, +m: Nat,
  -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +x: Nat, +y: Nat,
  +hx: {Nat.is_lt(x, n) == True{} : Bool}, +hy: {Nat.is_lt(y, m) == True{} : Bool}) ->
  {sf_eq(ta, ha, tb, hb, x, y) == Nat.is_eq(nth(A, x), nth(B, y)) : Bool}:
  %lookup(ta, ha, A, n, P, wa, x, hx) : {sf_eq(ta, ha, tb, hb, x, y) == Nat.is_eq(_, nth(B, y)) : Bool}
  %lookup(tb, hb, B, m, Q, wb, y, hy) : {sf_eq(ta, ha, tb, hb, x, y) == Nat.is_eq(Xd.tree_get(ta, ha, x), _) : Bool}
  {==}

# A bounded matching table segment is the same segment of the real files.
def sf_slices(+l: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +n: Nat, +m: Nat,
  -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +x: Nat, +y: Nat,
  +hx: {Nat.is_le(Nat.add(x, l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(y, l), m) == True{} : Bool}, +v: {sf_match(l, ta, ha, tb, hb, x, y) == True{} : Bool}) ->
  {sf_segment(l, A, x) == sf_segment(l, B, y) : List<&2, Nat>}:
  match l:
    case 0n:
      Equal.trans(List<&2, Nat>, sf_segment(0n, A, x), Nil{}, sf_segment(0n, B, y), take0(List.drop(&2, Nat, A, x)), sy(List<&2, Nat>, sf_segment(0n, B, y), Nil{}, take0(List.drop(&2, Nat, B, y))))
    case 1n+p:
      +hax = {sf_head_bound(x, p, n, hx) : {Nat.is_lt(x, n) == True{} : Bool}}
      +hby = {sf_head_bound(y, p, m, hy) : {Nat.is_lt(y, m) == True{} : Bool}}
      +heads = {nat_eq(nth(A, x), nth(B, y), Equal.trans(Bool, Nat.is_eq(nth(A, x), nth(B, y)), sf_eq(ta, ha, tb, hb, x, y), True{}, sy(Bool, sf_eq(ta, ha, tb, hb, x, y), Nat.is_eq(nth(A, x), nth(B, y)), sf_lookup_eq(ta, ha, tb, hb, A, B, n, m, P, Q, wa, wb, x, y, hax, hby)), and_l(sf_eq(ta, ha, tb, hb, x, y), sf_match(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)), v))) : {nth(A, x) == nth(B, y) : Nat}}
      %sy(List<&2, Nat>, sf_segment(1n+p, A, x), nth(A, x) <> sf_segment(p, A, Nat.add(x, 1n)), sf_segment_step(p, A, x, nc_cast2(x, n, List.length(&2, Nat, A), w_len(ta, ha, A, n, P, wa), hax))) : {_ == sf_segment(1n+p, B, y) : List<&2, Nat>}
      %sy(List<&2, Nat>, sf_segment(1n+p, B, y), nth(B, y) <> sf_segment(p, B, Nat.add(y, 1n)), sf_segment_step(p, B, y, nc_cast2(y, m, List.length(&2, Nat, B), w_len(tb, hb, B, m, Q, wb), hby))) : {nth(A, x) <> sf_segment(p, A, Nat.add(x, 1n)) == _ : List<&2, Nat>}
      %heads : {nth(A, x) <> sf_segment(p, A, Nat.add(x, 1n)) == _ <> sf_segment(p, B, Nat.add(y, 1n)) : List<&2, Nat>}
      Equal.cong(List<&2, Nat>, List<&2, Nat>, t => nth(A, x) <> t, sf_segment(p, A, Nat.add(x, 1n)), sf_segment(p, B, Nat.add(y, 1n)),
        sf_slices(p, ta, ha, tb, hb, A, B, n, m, P, Q, wa, wb, Nat.add(x, 1n), Nat.add(y, 1n), sf_tail_bound(x, p, n, hx), sf_tail_bound(y, p, m, hy), and_r(sf_eq(ta, ha, tb, hb, x, y), sf_match(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)), v)))

def SFPath(+l: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +x: Nat, +y: Nat) -> Type:
  {pv(reps(l, SM{}, Nil{}), sf_segment(l, A, x), sf_segment(l, B, y)) == True{} : Bool}
    & {pc(reps(l, SM{}, Nil{})) == 0n : Nat}

def sf_matching_path(+l: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +n: Nat, +m: Nat,
  -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +x: Nat, +y: Nat,
  +hx: {Nat.is_le(Nat.add(x, l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(y, l), m) == True{} : Bool}, v: {sf_match(l, ta, ha, tb, hb, x, y) == True{} : Bool}) ->
  SFPath(l, A, B, x, y):
  +len = {sf_segment_len(l, A, x, cast_right(Nat.add(x, l), List.length(&2, Nat, A), n, sy(Nat, List.length(&2, Nat, A), n, w_len(ta, ha, A, n, P, wa)), hx)) : {List.length(&2, Nat, sf_segment(l, A, x)) == l : Nat}}
  +seg = {sf_slices(l, ta, ha, tb, hb, A, B, n, m, P, Q, wa, wb, x, y, hx, hy, v) : {sf_segment(l, A, x) == sf_segment(l, B, y) : List<&2, Nat>}}
  pvproof = {(
    %len : {pv(reps(_, SM{}, Nil{}), sf_segment(l, A, x), sf_segment(l, B, y)) == True{} : Bool}
    %seg : {pv(reps(List.length(&2, Nat, sf_segment(l, A, x)), SM{}, Nil{}), sf_segment(l, A, x), _) == True{} : Bool}
    pv_self(sf_segment(l, A, x))
    ) : {pv(reps(l, SM{}, Nil{}), sf_segment(l, A, x), sf_segment(l, B, y)) == True{} : Bool}}
  (pvproof, pc_m(l, Nil{}))

# The actual loop, started with accumulator zero, supplies a valid path
# of cost zero. The input fuel must fit inside both files.
def sf_path(+r: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +n: Nat, +m: Nat,
  -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +x: Nat, +y: Nat,
  hx: {Nat.is_le(Nat.add(x, r), n) == True{} : Bool}, hy: {Nat.is_le(Nat.add(y, r), m) == True{} : Bool}) ->
  SFPath(Xd.slide_f(r, ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)), A, B, x, y):
  +eq = sf_eq(ta, ha, tb, hb, x, y)
  +l = sf_len(r, ta, ha, tb, hb, x, y, eq)
  +hl = {sf_bound(r, ta, ha, tb, hb, x, y, eq) : {Nat.is_le(l, r) == True{} : Bool}}
  %sy(Nat, Xd.slide_f(r, ta, ha, tb, hb, x, y, 0n, eq), l, sf_acc(r, ta, ha, tb, hb, x, y, 0n, eq)) : SFPath(_, A, B, x, y)
  sf_matching_path(l, ta, ha, tb, hb, A, B, n, m, P, Q, wa, wb, x, y,
    le_trans(Nat.add(x, l), Nat.add(x, r), n, le_mono(x, x, l, r, le_refl(x), hl), hx),
    le_trans(Nat.add(y, l), Nat.add(y, r), m, le_mono(y, y, l, r, le_refl(y), hl), hy),
    sf_matches(r, ta, ha, tb, hb, x, y, eq, {==}))

def sf_slide_greatest(+l: Nat, +r: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +x: Nat, +y: Nat,
  h: {Nat.is_le(l, r) == True{} : Bool}, v: {sf_match(l, ta, ha, tb, hb, x, y) == True{} : Bool}) ->
  {Nat.is_le(l, Xd.slide_f(r, ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y))) == True{} : Bool}:
  %sy(Nat, Xd.slide_f(r, ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)), sf_len(r, ta, ha, tb, hb, x, y, sf_eq(ta, ha, tb, hb, x, y)), sf_acc(r, ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y))) : {Nat.is_le(l, _) == True{} : Bool}
  sf_greatest(l, r, ta, ha, tb, hb, x, y, sf_eq(ta, ha, tb, hb, x, y), {==}, h, v)

# Discarding a prefix of a matching segment leaves a matching segment.
def sf_match_suffix(+d: Nat, +l: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +x: Nat, +y: Nat,
  h: {Nat.is_le(d, l) == True{} : Bool}, +v: {sf_match(l, ta, ha, tb, hb, x, y) == True{} : Bool}) ->
  {sf_match(Nat.sub(l, d), ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d)) == True{} : Bool}:
  match d l:
    case 0n _:
      %sy(Nat, Nat.sub(l, 0n), l, sub_zero(l)) : {sf_match(_, ta, ha, tb, hb, Nat.add(x, 0n), Nat.add(y, 0n)) == True{} : Bool}
      %sy(Nat, Nat.add(x, 0n), x, add_zero(x)) : {sf_match(l, ta, ha, tb, hb, _, Nat.add(y, 0n)) == True{} : Bool}
      %sy(Nat, Nat.add(y, 0n), y, add_zero(y)) : {sf_match(l, ta, ha, tb, hb, x, _) == True{} : Bool}
      v
    case 1n+p 0n:
      ex_ft({sf_match(Nat.sub(0n, 1n+p), ta, ha, tb, hb, Nat.add(x, 1n+p), Nat.add(y, 1n+p)) == True{} : Bool}, h)
    case 1n+p 1n+q:
      %add_one_left(x, p) : {sf_match(Nat.sub(q, p), ta, ha, tb, hb, _, Nat.add(y, 1n+p)) == True{} : Bool}
      %add_one_left(y, p) : {sf_match(Nat.sub(q, p), ta, ha, tb, hb, Nat.add(Nat.add(x, 1n), p), _) == True{} : Bool}
      sf_match_suffix(p, q, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n), h, and_r(sf_eq(ta, ha, tb, hb, x, y), sf_match(q, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)), v))

def sf_not_le(a: Nat, b: Nat, e: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.is_lt(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      ex_tf({Nat.is_lt(0n, 0n) == True{} : Bool}, e)
    case 0n 1n+q:
      ex_tf({Nat.is_lt(1n+q, 0n) == True{} : Bool}, e)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      sf_not_le(p, q, e)

def sf_sub_bound(d: Nat, +l: Nat, +r: Nat, h: {Nat.is_le(l, Nat.add(d, r)) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(l, d), r) == True{} : Bool}:
  match d l:
    case 0n _:
      %sy(Nat, Nat.sub(l, 0n), l, sub_zero(l)) : {Nat.is_le(_, r) == True{} : Bool}
      h
    case 1n+p 0n:
      le_zero(r)
    case 1n+p 1n+q:
      sf_sub_bound(p, q, r, h)

def sf_shift_bound(c: Bool, +d: Nat, +r: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +x: Nat, +y: Nat, +l: Nat,
  e: {Nat.is_le(l, d) == c : Bool}, h: {Nat.is_le(l, Nat.add(d, r)) == True{} : Bool}, v: {sf_match(l, ta, ha, tb, hb, x, y) == True{} : Bool}) ->
  {Nat.is_le(l, Nat.add(d, sf_len(r, ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d), sf_eq(ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d))))) == True{} : Bool}:
  match c:
    case True{}:
      le_trans(l, d, Nat.add(d, sf_len(r, ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d), sf_eq(ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d)))), e,
        le_add_r(d, sf_len(r, ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d), sf_eq(ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d)))))
    case False{}:
      +dl = {le_down(d, l, le_of_lt(d, l, sf_not_le(l, d, e))) : {Nat.is_le(d, l) == True{} : Bool}}
      %add_sub(d, l, dl) : {Nat.is_le(_, Nat.add(d, sf_len(r, ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d), sf_eq(ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d))))) == True{} : Bool}
      le_mono(d, d, Nat.sub(l, d), sf_len(r, ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d), sf_eq(ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d))), le_refl(d),
        sf_greatest(Nat.sub(l, d), r, ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d), sf_eq(ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d)), {==}, sf_sub_bound(d, l, r, h), sf_match_suffix(d, l, ta, ha, tb, hb, x, y, dl, v)))

# Starting farther along the same diagonal cannot finish behind the
# earlier start, when both searches have the same end boundary. This
# is the local dominance fact needed when choosing the larger predecessor.
def sf_monotone(+d: Nat, +r: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +x: Nat, +y: Nat) ->
  {Nat.is_le(Xd.slide_f(Nat.add(d, r), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)), Nat.add(d, Xd.slide_f(r, ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d), 0n, sf_eq(ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d))))) == True{} : Bool}:
  +l = sf_len(Nat.add(d, r), ta, ha, tb, hb, x, y, sf_eq(ta, ha, tb, hb, x, y))
  %sy(Nat, Xd.slide_f(Nat.add(d, r), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)), l, sf_acc(Nat.add(d, r), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y))) : {Nat.is_le(_, Nat.add(d, Xd.slide_f(r, ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d), 0n, sf_eq(ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d))))) == True{} : Bool}
  %sy(Nat, Xd.slide_f(r, ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d), 0n, sf_eq(ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d))), sf_len(r, ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d), sf_eq(ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d))), sf_acc(r, ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d), 0n, sf_eq(ta, ha, tb, hb, Nat.add(x, d), Nat.add(y, d)))) : {Nat.is_le(l, Nat.add(d, _)) == True{} : Bool}
  sf_shift_bound(Nat.is_le(l, d), d, r, ta, ha, tb, hb, x, y, l, {==}, sf_bound(Nat.add(d, r), ta, ha, tb, hb, x, y, sf_eq(ta, ha, tb, hb, x, y)), sf_matches(Nat.add(d, r), ta, ha, tb, hb, x, y, sf_eq(ta, ha, tb, hb, x, y), {==}))

# The scan chooses max(lo + 1, hi), even though git tests lo >= hi.
def kf_step(+lo: Nat, +hi: Nat) -> Nat:
  Xd.nat_pick(Nat.is_ge(lo, hi), Nat.add(lo, 1n), hi)

def kf_pick_succ(c: Bool, -a: Nat, -b: Nat) -> {Xd.nat_pick(c, 1n+a, 1n+b) == 1n+Xd.nat_pick(c, a, b) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def kf_choice(+lo: Nat, +hi: Nat) -> {kf_step(lo, hi) == Nat.max(Nat.add(lo, 1n), hi) : Nat}:
  match lo hi:
    case 0n 0n:
      {==}
    case 0n 1n+p:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      Equal.trans(Nat, Xd.nat_pick(Nat.is_ge(p, q), 1n+Nat.add(p, 1n), 1n+q), 1n+kf_step(p, q), 1n+Nat.max(Nat.add(p, 1n), q),
        kf_pick_succ(Nat.is_ge(p, q), Nat.add(p, 1n), q), Equal.cong(Nat, Nat, v => 1n+v, kf_step(p, q), Nat.max(Nat.add(p, 1n), q), kf_choice(p, q)))

# A declarative, highest-diagonal-first view of the forward scan.
# This is a recurrence on the K values, not yet a reachability invariant.
def kf_value(+lo: Nat, +hi: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +d: Nat) -> Nat:
  +v = kf_step(lo, hi)
  +i2 = Nat.sub(Nat.add(v, z), d)
  +x = Nat.sub(v, bb)
  +y = Nat.sub(i2, bb)
  Nat.add(v, Xd.slide_f(Nat.min(Nat.sub(Nat.add(n, bb), v), Nat.sub(Nat.add(m, bb), i2)), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)))

def kf_values(c: Nat, lo_list: List<&2, Nat>, +sent: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat,
  +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +d: Nat, +hi: Nat) -> List<&2, Nat>:
  match c lo_list:
    case 0n _:
      Nil{}
    case 1n+p Nil{}:
      kf_value(sent, hi, ta, ha, tb, hb, n, m, z, bb, d) <> kf_values(p, Nil{}, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), sent)
    case 1n+p +lo <> t:
      kf_value(lo, hi, ta, ha, tb, hb, n, m, z, bb, d) <> kf_values(p, t, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), lo)

def scan_values(s: Xd.Scan) -> List<&2, Nat>:
  match s:
    case Xd.Scan{k, _}:
      k

def kf_values_width(c: Nat, lo_list: List<&2, Nat>, +sent: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat,
  +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +d: Nat, +hi: Nat) ->
  {List.length(&2, Nat, kf_values(c, lo_list, sent, ta, ha, tb, hb, n, m, z, bb, d, hi)) == c : Nat}:
  match c lo_list:
    case 0n Nil{}:
      {==}
    case 0n _ <> _:
      {==}
    case 1n+p Nil{}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Nat, kf_values(p, Nil{}, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), sent)), p,
        kf_values_width(p, Nil{}, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), sent))
    case 1n+p +lo <> t:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Nat, kf_values(p, t, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), lo)), p,
        kf_values_width(p, t, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), lo))

def kf_scan_values(c: Nat, lo_list: List<&2, Nat>, +sent: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat,
  +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +d: Nat, +hi: Nat, acc: List<&2, Nat>, +snake: Bool) ->
  {scan_values(Xd.fscan(c, lo_list, sent, ta, ha, tb, hb, n, m, z, bb, d, hi, acc, snake)) == List.reverse.go(&2, Nat, kf_values(c, lo_list, sent, ta, ha, tb, hb, n, m, z, bb, d, hi), acc) : List<&2, Nat>}:
  match c lo_list:
    case 0n Nil{}:
      {==}
    case 0n _ <> _:
      {==}
    case 1n+p Nil{}:
      +v = kf_step(sent, hi)
      +i2 = Nat.sub(Nat.add(v, z), d)
      +x = Nat.sub(v, bb)
      +y = Nat.sub(i2, bb)
      +k = Xd.slide_f(Nat.min(Nat.sub(Nat.add(n, bb), v), Nat.sub(Nat.add(m, bb), i2)), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y))
      kf_scan_values(p, Nil{}, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), sent, Nat.add(v, k) <> acc, snake || Nat.is_gt(k, 20n))
    case 1n+p +lo <> t:
      +v = kf_step(lo, hi)
      +i2 = Nat.sub(Nat.add(v, z), d)
      +x = Nat.sub(v, bb)
      +y = Nat.sub(i2, bb)
      +k = Xd.slide_f(Nat.min(Nat.sub(Nat.add(n, bb), v), Nat.sub(Nat.add(m, bb), i2)), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y))
      kf_scan_values(p, t, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), lo, Nat.add(v, k) <> acc, snake || Nat.is_gt(k, 20n))

def kf_scan_order(+c: Nat, +lo_list: List<&2, Nat>, +sent: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat,
  +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +d: Nat, +hi: Nat, +snake: Bool) ->
  {List.reverse(&2, Nat, scan_values(Xd.fscan(c, lo_list, sent, ta, ha, tb, hb, n, m, z, bb, d, hi, Nil{}, snake))) == kf_values(c, lo_list, sent, ta, ha, tb, hb, n, m, z, bb, d, hi) : List<&2, Nat>}:
  %sy(List<&2, Nat>, scan_values(Xd.fscan(c, lo_list, sent, ta, ha, tb, hb, n, m, z, bb, d, hi, Nil{}, snake)), List.reverse(&2, Nat, kf_values(c, lo_list, sent, ta, ha, tb, hb, n, m, z, bb, d, hi)), kf_scan_values(c, lo_list, sent, ta, ha, tb, hb, n, m, z, bb, d, hi, Nil{}, snake)) : {List.reverse(&2, Nat, _) == kf_values(c, lo_list, sent, ta, ha, tb, hb, n, m, z, bb, d, hi) : List<&2, Nat>}
  rev_rev(kf_values(c, lo_list, sent, ta, ha, tb, hb, n, m, z, bb, d, hi))

# Bias arithmetic for a real point (x, y) on diagonal d. The equation
# x + z = d + y avoids subtraction until its nonnegative result is known.
def kf_sub_shift(+bb: Nat, +n: Nat, +x: Nat) -> {Nat.sub(Nat.add(n, bb), Nat.add(x, bb)) == Nat.sub(n, x) : Nat}:
  match bb:
    case 0n:
      %sy(Nat, Nat.add(n, 0n), n, add_zero(n)) : {Nat.sub(_, Nat.add(x, 0n)) == Nat.sub(n, x) : Nat}
      %sy(Nat, Nat.add(x, 0n), x, add_zero(x)) : {Nat.sub(n, _) == Nat.sub(n, x) : Nat}
      {==}
    case 1n+p:
      %sy(Nat, Nat.add(n, 1n+p), 1n+Nat.add(n, p), add_succ(n, p)) : {Nat.sub(_, Nat.add(x, 1n+p)) == Nat.sub(n, x) : Nat}
      %sy(Nat, Nat.add(x, 1n+p), 1n+Nat.add(x, p), add_succ(x, p)) : {Nat.sub(1n+Nat.add(n, p), _) == Nat.sub(n, x) : Nat}
      kf_sub_shift(p, n, x)

def kf_add_swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c), Nat.add(b, Nat.add(a, c)), sy(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), add_assoc(a, b, c)),
    Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)), Equal.cong(Nat, Nat, v => Nat.add(v, c), Nat.add(a, b), Nat.add(b, a), add_comm(a, b)), add_assoc(b, a, c)))

def kf_decode(+bb: Nat, +x: Nat, +y: Nat, +z: Nat, +d: Nat, hd: {Nat.add(x, z) == Nat.add(d, y) : Nat}) ->
  {Nat.sub(Nat.add(Nat.add(bb, x), z), d) == Nat.add(bb, y) : Nat}:
  %sy(Nat, Nat.add(Nat.add(bb, x), z), Nat.add(bb, Nat.add(x, z)), add_assoc(bb, x, z)) : {Nat.sub(_, d) == Nat.add(bb, y) : Nat}
  %sy(Nat, Nat.add(x, z), Nat.add(d, y), hd) : {Nat.sub(Nat.add(bb, _), d) == Nat.add(bb, y) : Nat}
  %sy(Nat, Nat.add(bb, Nat.add(d, y)), Nat.add(d, Nat.add(bb, y)), kf_add_swap(bb, d, y)) : {Nat.sub(_, d) == Nat.add(bb, y) : Nat}
  sub_of_add(d, Nat.add(bb, y))

def kf_room(+n: Nat, +bb: Nat, +x: Nat) -> {Nat.sub(Nat.add(n, bb), Nat.add(bb, x)) == Nat.sub(n, x) : Nat}:
  %sy(Nat, Nat.add(bb, x), Nat.add(x, bb), add_comm(bb, x)) : {Nat.sub(Nat.add(n, bb), _) == Nat.sub(n, x) : Nat}
  kf_sub_shift(bb, n, x)

def kf_min_l(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      kf_min_l(p, q)

def kf_min_r(a: Nat, +b: Nat) -> {Nat.is_le(Nat.min(a, b), b) == True{} : Bool}:
  match a b:
    case 0n _:
      le_zero(b)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      kf_min_r(p, q)

def kf_fuel(+n: Nat, +m: Nat, +x: Nat, +y: Nat) -> Nat:
  Nat.min(Nat.sub(n, x), Nat.sub(m, y))

def kf_fuel_x(+n: Nat, +m: Nat, +x: Nat, +y: Nat, h: {Nat.is_le(x, n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(x, kf_fuel(n, m, x, y)), n) == True{} : Bool}:
  %add_sub(x, n, h) : {Nat.is_le(Nat.add(x, kf_fuel(n, m, x, y)), _) == True{} : Bool}
  le_mono(x, x, kf_fuel(n, m, x, y), Nat.sub(n, x), le_refl(x), kf_min_l(Nat.sub(n, x), Nat.sub(m, y)))

def kf_fuel_y(+n: Nat, +m: Nat, +x: Nat, +y: Nat, h: {Nat.is_le(y, m) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(y, kf_fuel(n, m, x, y)), m) == True{} : Bool}:
  %add_sub(y, m, h) : {Nat.is_le(Nat.add(y, kf_fuel(n, m, x, y)), _) == True{} : Bool}
  le_mono(y, y, kf_fuel(n, m, x, y), Nat.sub(m, y), le_refl(y), kf_min_r(Nat.sub(n, x), Nat.sub(m, y)))

# A forward scan entry at an in-box start is exactly the unbiased snake
# endpoint, re-biased by bb. No sentinel is treated as a valid point.
def kf_value_unbias(+lo: Nat, +hi: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +d: Nat, +x: Nat, +y: Nat,
  hs: {kf_step(lo, hi) == Nat.add(bb, x) : Nat}, hd: {Nat.add(x, z) == Nat.add(d, y) : Nat}) ->
  {kf_value(lo, hi, ta, ha, tb, hb, n, m, z, bb, d) == Nat.add(bb, Nat.add(x, Xd.slide_f(kf_fuel(n, m, x, y), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)))) : Nat}:
  %sy(Nat, kf_step(lo, hi), Nat.add(bb, x), hs) : {Nat.add(_, Xd.slide_f(Nat.min(Nat.sub(Nat.add(n, bb), _), Nat.sub(Nat.add(m, bb), Nat.sub(Nat.add(_, z), d))), ta, ha, tb, hb, Nat.sub(_, bb), Nat.sub(Nat.sub(Nat.add(_, z), d), bb), 0n, sf_eq(ta, ha, tb, hb, Nat.sub(_, bb), Nat.sub(Nat.sub(Nat.add(_, z), d), bb)))) == Nat.add(bb, Nat.add(x, Xd.slide_f(kf_fuel(n, m, x, y), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)))) : Nat}
  %sy(Nat, Nat.sub(Nat.add(Nat.add(bb, x), z), d), Nat.add(bb, y), kf_decode(bb, x, y, z, d, hd)) : {Nat.add(Nat.add(bb, x), Xd.slide_f(Nat.min(Nat.sub(Nat.add(n, bb), Nat.add(bb, x)), Nat.sub(Nat.add(m, bb), _)), ta, ha, tb, hb, Nat.sub(Nat.add(bb, x), bb), Nat.sub(_, bb), 0n, sf_eq(ta, ha, tb, hb, Nat.sub(Nat.add(bb, x), bb), Nat.sub(_, bb)))) == Nat.add(bb, Nat.add(x, Xd.slide_f(kf_fuel(n, m, x, y), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)))) : Nat}
  %sy(Nat, Nat.sub(Nat.add(bb, x), bb), x, sub_of_add(bb, x)) : {Nat.add(Nat.add(bb, x), Xd.slide_f(Nat.min(Nat.sub(Nat.add(n, bb), Nat.add(bb, x)), Nat.sub(Nat.add(m, bb), Nat.add(bb, y))), ta, ha, tb, hb, _, Nat.sub(Nat.add(bb, y), bb), 0n, sf_eq(ta, ha, tb, hb, _, Nat.sub(Nat.add(bb, y), bb)))) == Nat.add(bb, Nat.add(x, Xd.slide_f(kf_fuel(n, m, x, y), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)))) : Nat}
  %sy(Nat, Nat.sub(Nat.add(bb, y), bb), y, sub_of_add(bb, y)) : {Nat.add(Nat.add(bb, x), Xd.slide_f(Nat.min(Nat.sub(Nat.add(n, bb), Nat.add(bb, x)), Nat.sub(Nat.add(m, bb), Nat.add(bb, y))), ta, ha, tb, hb, x, _, 0n, sf_eq(ta, ha, tb, hb, x, _))) == Nat.add(bb, Nat.add(x, Xd.slide_f(kf_fuel(n, m, x, y), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)))) : Nat}
  %sy(Nat, Nat.sub(Nat.add(n, bb), Nat.add(bb, x)), Nat.sub(n, x), kf_room(n, bb, x)) : {Nat.add(Nat.add(bb, x), Xd.slide_f(Nat.min(_, Nat.sub(Nat.add(m, bb), Nat.add(bb, y))), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y))) == Nat.add(bb, Nat.add(x, Xd.slide_f(kf_fuel(n, m, x, y), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)))) : Nat}
  %sy(Nat, Nat.sub(Nat.add(m, bb), Nat.add(bb, y)), Nat.sub(m, y), kf_room(m, bb, y)) : {Nat.add(Nat.add(bb, x), Xd.slide_f(Nat.min(Nat.sub(n, x), _), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y))) == Nat.add(bb, Nat.add(x, Xd.slide_f(kf_fuel(n, m, x, y), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)))) : Nat}
  add_assoc(bb, x, Xd.slide_f(kf_fuel(n, m, x, y), ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)))

def sf_slide_bound(+r: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +x: Nat, +y: Nat) ->
  {Nat.is_le(Xd.slide_f(r, ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)), r) == True{} : Bool}:
  %sy(Nat, Xd.slide_f(r, ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y)), sf_len(r, ta, ha, tb, hb, x, y, sf_eq(ta, ha, tb, hb, x, y)), sf_acc(r, ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y))) : {Nat.is_le(_, r) == True{} : Bool}
  sf_bound(r, ta, ha, tb, hb, x, y, sf_eq(ta, ha, tb, hb, x, y))

# Local forward-step soundness: an in-box predecessor choice extends
# along a valid zero-cost path, stays inside the box, and gives the
# exact scalar stored by fscan.
def kf_extension(+lo: Nat, +hi: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +n: Nat, +m: Nat,
  -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +z: Nat, +bb: Nat, +d: Nat, +x: Nat, +y: Nat,
  hs: {kf_step(lo, hi) == Nat.add(bb, x) : Nat}, hd: {Nat.add(x, z) == Nat.add(d, y) : Nat}, hx: {Nat.is_le(x, n) == True{} : Bool}, hy: {Nat.is_le(y, m) == True{} : Bool}) ->
  &l:Nat -> ({kf_value(lo, hi, ta, ha, tb, hb, n, m, z, bb, d) == Nat.add(bb, Nat.add(x, l)) : Nat}
    & ({Nat.is_le(Nat.add(x, l), n) == True{} : Bool} & ({Nat.is_le(Nat.add(y, l), m) == True{} : Bool} & SFPath(l, A, B, x, y)))):
  +r = kf_fuel(n, m, x, y)
  +l = Xd.slide_f(r, ta, ha, tb, hb, x, y, 0n, sf_eq(ta, ha, tb, hb, x, y))
  +hxr = {kf_fuel_x(n, m, x, y, hx) : {Nat.is_le(Nat.add(x, r), n) == True{} : Bool}}
  +hyr = {kf_fuel_y(n, m, x, y, hy) : {Nat.is_le(Nat.add(y, r), m) == True{} : Bool}}
  +hl = {sf_slide_bound(r, ta, ha, tb, hb, x, y) : {Nat.is_le(l, r) == True{} : Bool}}
  (l, (kf_value_unbias(lo, hi, ta, ha, tb, hb, n, m, z, bb, d, x, y, hs, hd),
    (le_trans(Nat.add(x, l), Nat.add(x, r), n, le_mono(x, x, l, r, le_refl(x), hl), hxr),
      (le_trans(Nat.add(y, l), Nat.add(y, r), m, le_mono(y, y, l, r, le_refl(y), hl), hyr), sf_path(r, ta, ha, tb, hb, A, B, n, m, P, Q, wa, wb, x, y, hxr, hyr)))))

# Attach a snake witness to a path reaching its start. This gives a
# path between the longer prefixes without changing the edit cost.
def sf_extend_path(+q: List<&2, Step>, +l: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +x: Nat, +y: Nat,
  vq: {pv(q, List.take(&2, Nat, A, x), List.take(&2, Nat, B, y)) == True{} : Bool}, vs: SFPath(l, A, B, x, y)) ->
  {pv(List.append(&2, Step, q, reps(l, SM{}, Nil{})), List.take(&2, Nat, A, Nat.add(x, l)), List.take(&2, Nat, B, Nat.add(y, l))) == True{} : Bool}
    & {pc(List.append(&2, Step, q, reps(l, SM{}, Nil{}))) == pc(q) : Nat}:
  match vs:
    case (v, c):
      ev = {(
        %take_app(A, x, l) : {pv(List.append(&2, Step, q, reps(l, SM{}, Nil{})), _, List.take(&2, Nat, B, Nat.add(y, l))) == True{} : Bool}
        %take_app(B, y, l) : {pv(List.append(&2, Step, q, reps(l, SM{}, Nil{})), List.append(&2, Nat, List.take(&2, Nat, A, x), sf_segment(l, A, x)), _) == True{} : Bool}
        pv_app(q, reps(l, SM{}, Nil{}), List.take(&2, Nat, A, x), sf_segment(l, A, x), List.take(&2, Nat, B, y), sf_segment(l, B, y), vq, v)
        ) : {pv(List.append(&2, Step, q, reps(l, SM{}, Nil{})), List.take(&2, Nat, A, Nat.add(x, l)), List.take(&2, Nat, B, Nat.add(y, l))) == True{} : Bool}}
      ec = {Equal.trans(Nat, pc(List.append(&2, Step, q, reps(l, SM{}, Nil{}))), Nat.add(pc(q), pc(reps(l, SM{}, Nil{}))), pc(q), pc_app(q, reps(l, SM{}, Nil{})), Equal.trans(Nat, Nat.add(pc(q), pc(reps(l, SM{}, Nil{}))), Nat.add(pc(q), 0n), pc(q), Equal.cong(Nat, Nat, k => Nat.add(pc(q), k), pc(reps(l, SM{}, Nil{})), 0n, c), add_zero(pc(q)))) : {pc(List.append(&2, Step, q, reps(l, SM{}, Nil{}))) == pc(q) : Nat}}
      (ev, ec)

# Minimal-mode child flags are independent of the overlap/fuel proof.
# PhaseMin excludes an already-supplied nonminimal heuristic result.
def SplMin(s: Xd.Spl) -> Bool:
  match s:
    case Xd.Spl{_, _, lo, hi}:
      Bool.and(lo, hi)

def PhaseMin(st: Xd.Phase) -> Bool:
  match st:
    case Xd.PStart{_, _}:
      True{}
    case Xd.PFwd{_, _}:
      True{}
    case Xd.PChkF{_, _, _, _}:
      True{}
    case Xd.PBwd{_, _, _}:
      True{}
    case Xd.PChkB{_, _, _, _}:
      True{}
    case Xd.PDec{Xd.DNext{}, _, _}:
      True{}
    case Xd.PDec{Xd.DDone{s}, _, _}:
      SplMin(s)

def split_min_flags(f: Nat, +ec: Nat, +mx: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat,
  +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +odd: Bool, +fmin: Nat, +fmax: Nat, +bmin: Nat, +bmax: Nat, st: Xd.Phase,
  v: {PhaseMin(st) == True{} : Bool}) ->
  {SplMin(Xd.split_go(f, ec, True{}, mx, ta, ha, tb, hb, n, m, z, bb, odd, fmin, fmax, bmin, bmax, st)) == True{} : Bool}:
  match f st:
    case 0n _:
      {==}
    case 1n+p Xd.PStart{fk, bk}:
      +dmax = Nat.add(n, z)
      +lo = Xd.edge_lo(fmin)
      +hi = Xd.edge_hi(fmax, dmax)
      split_min_flags(p, ec, mx, ta, ha, tb, hb, n, m, z, bb, odd, lo, hi, bmin, bmax,
        Xd.PFwd{Xd.fstart(Xd.span(lo, hi), Nat.is_lt(fmax, dmax), fk, Nat.sub(bb, 1n), ta, ha, tb, hb, n, m, z, bb, hi), bk}, {==})
    case 1n+p Xd.PFwd{Xd.Scan{kr, sn}, +bk}:
      +fk = List.reverse(&2, Nat, kr)
      split_min_flags(p, ec, mx, ta, ha, tb, hb, n, m, z, bb, odd, fmin, fmax, bmin, bmax,
        Xd.PChkF{Xd.check(odd, Nat.add(Nat.mul(2n, ec), 6n), fk, fmax, bk, bmax, False{}), fk, bk, sn}, {==})
    case 1n+p Xd.PChkF{Xd.FHit{_, _}, _, _, _}:
      {==}
    case 1n+p Xd.PChkF{Xd.FNone{}, fk, bk, sn}:
      +dmax = Nat.add(n, z)
      +lo = Xd.edge_lo(bmin)
      +hi = Xd.edge_hi(bmax, dmax)
      split_min_flags(p, ec, mx, ta, ha, tb, hb, n, m, z, bb, odd, fmin, fmax, lo, hi,
        Xd.PBwd{Xd.bstart(Xd.span(lo, hi), Nat.is_lt(bmax, dmax), bk, Nat.add(Nat.mul(3n, bb), Nat.add(n, m)), ta, ha, tb, hb, z, bb, hi), fk, sn}, {==})
    case 1n+p Xd.PBwd{Xd.Scan{kr, bs}, +fk, sn}:
      +bk = List.reverse(&2, Nat, kr)
      split_min_flags(p, ec, mx, ta, ha, tb, hb, n, m, z, bb, odd, fmin, fmax, bmin, bmax,
        Xd.PChkB{Xd.check(Bool.not(odd), Nat.add(Nat.mul(2n, ec), 6n), bk, bmax, fk, fmax, True{}), fk, bk, sn || bs}, {==})
    case 1n+p Xd.PChkB{Xd.FHit{_, _}, _, _, _}:
      {==}
    case 1n+p Xd.PChkB{Xd.FNone{}, +fk, +bk, sn}:
      split_min_flags(p, ec, mx, ta, ha, tb, hb, n, m, z, bb, odd, fmin, fmax, bmin, bmax,
        Xd.PDec{Xd.decide(True{}, sn, ec, mx, fk, fmax, bk, bmax, n, m, z, bb, ta, ha, tb, hb), fk, bk}, {==})
    case 1n+p Xd.PDec{Xd.DDone{s}, _, _}:
      v
    case 1n+p Xd.PDec{Xd.DNext{}, fk, bk}:
      split_min_flags(p, Nat.add(ec, 1n), mx, ta, ha, tb, hb, n, m, z, bb, odd, fmin, fmax, bmin, bmax, Xd.PStart{fk, bk}, {==})

def split_run_min_flags(+mx: Nat, ta: Xd.Tab, tb: Xd.Tab, +n: Nat, +m: Nat) -> {SplMin(Xd.split.run(True{}, mx, ta, tb, n, m)) == True{} : Bool}:
  match ta tb:
    case Xd.Tab{+t1, +h1} Xd.Tab{+t2, +h2}:
      +z = Nat.add(m, 1n)
      +bb = Nat.add(Nat.add(n, m), 5n)
      split_min_flags(Nat.mul(8n, Nat.add(Nat.add(n, m), 4n)), 1n, mx, t1, h1, t2, h2, n, m, z, bb,
        Nat.is_eq(Nat.mod(Nat.add(n, m), 2n), 1n), z, z, Nat.add(n, 1n), Nat.add(n, 1n), Xd.PStart{[bb], [Nat.add(bb, n)]}, {==})

def split_min_children(+mx: Nat, a: List<&2, Nat>, b: List<&2, Nat>, +n: Nat, +m: Nat) -> {SplMin(Xd.split(True{}, mx, a, b, n, m)) == True{} : Bool}:
  split_run_min_flags(mx, Xd.tab_make(a, n), Xd.tab_make(b, m), n, m)

# Stage 3: forward dominance
# --------------------------
# ppv is a prefix path. Steps may pass the end of a file: only a match
# needs real lines. A prefix path that stays in the box is a real path.

def ex(q: List<&2, Step>) -> Nat:
  match q:
    case Nil{}:
      0n
    case SD{} <> t:
      1n+ex(t)
    case SI{} <> t:
      ex(t)
    case SM{} <> t:
      1n+ex(t)

def ey(q: List<&2, Step>) -> Nat:
  match q:
    case Nil{}:
      0n
    case SD{} <> t:
      ey(t)
    case SI{} <> t:
      1n+ey(t)
    case SM{} <> t:
      1n+ey(t)

def ppv(q: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>) -> Bool:
  match q:
    case Nil{}:
      True{}
    case SD{} <> t:
      ppv(t, um_tl(A), B)
    case SI{} <> t:
      ppv(t, A, um_tl(B))
    case SM{} <> t:
      Bool.and(Xd.heads_eq(A, B), ppv(t, um_tl(A), um_tl(B)))

def drop_tl(A: List<&2, Nat>, +k: Nat) -> {List.drop(&2, Nat, um_tl(A), k) == List.drop(&2, Nat, A, 1n+k) : List<&2, Nat>}:
  match A:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

def ppv_0(+p2: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>, e: {ppv(p2, A, B) == True{} : Bool}) -> {ppv(p2, List.drop(&2, Nat, A, 0n), List.drop(&2, Nat, B, 0n)) == True{} : Bool}:
  %sy(List<&2, Nat>, List.drop(&2, Nat, A, 0n), A, drop0(A)) : {ppv(p2, _, List.drop(&2, Nat, B, 0n)) == True{} : Bool}
  %sy(List<&2, Nat>, List.drop(&2, Nat, B, 0n), B, drop0(B)) : {ppv(p2, A, _) == True{} : Bool}
  e

def ppv_cast_a2(+t: List<&2, Step>, +p2: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>, v: {ppv(p2, List.drop(&2, Nat, um_tl(A), ex(t)), List.drop(&2, Nat, B, ey(t))) == True{} : Bool}) -> {ppv(p2, List.drop(&2, Nat, A, 1n+ex(t)), List.drop(&2, Nat, B, ey(t))) == True{} : Bool}:
  %drop_tl(A, ex(t)) : {ppv(p2, _, List.drop(&2, Nat, B, ey(t))) == True{} : Bool}
  v

def ppv_cast_a(+t: List<&2, Step>, +p2: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>, r: {ppv(t, um_tl(A), B) == True{} : Bool} & {ppv(p2, List.drop(&2, Nat, um_tl(A), ex(t)), List.drop(&2, Nat, B, ey(t))) == True{} : Bool}) ->
  {ppv(SD{} <> t, A, B) == True{} : Bool} & {ppv(p2, List.drop(&2, Nat, A, 1n+ex(t)), List.drop(&2, Nat, B, ey(t))) == True{} : Bool}:
  match r:
    case (u, v):
      (u, ppv_cast_a2(t, p2, A, B, v))

def ppv_cast_b2(+t: List<&2, Step>, +p2: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>, v: {ppv(p2, List.drop(&2, Nat, A, ex(t)), List.drop(&2, Nat, um_tl(B), ey(t))) == True{} : Bool}) -> {ppv(p2, List.drop(&2, Nat, A, ex(t)), List.drop(&2, Nat, B, 1n+ey(t))) == True{} : Bool}:
  %drop_tl(B, ey(t)) : {ppv(p2, List.drop(&2, Nat, A, ex(t)), _) == True{} : Bool}
  v

def ppv_cast_b(+t: List<&2, Step>, +p2: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>, r: {ppv(t, A, um_tl(B)) == True{} : Bool} & {ppv(p2, List.drop(&2, Nat, A, ex(t)), List.drop(&2, Nat, um_tl(B), ey(t))) == True{} : Bool}) ->
  {ppv(SI{} <> t, A, B) == True{} : Bool} & {ppv(p2, List.drop(&2, Nat, A, ex(t)), List.drop(&2, Nat, B, 1n+ey(t))) == True{} : Bool}:
  match r:
    case (u, v):
      (u, ppv_cast_b2(t, p2, A, B, v))

def ppv_cast_m2(+t: List<&2, Step>, +p2: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>, v: {ppv(p2, List.drop(&2, Nat, um_tl(A), ex(t)), List.drop(&2, Nat, um_tl(B), ey(t))) == True{} : Bool}) -> {ppv(p2, List.drop(&2, Nat, A, 1n+ex(t)), List.drop(&2, Nat, B, 1n+ey(t))) == True{} : Bool}:
  %drop_tl(A, ex(t)) : {ppv(p2, _, List.drop(&2, Nat, B, 1n+ey(t))) == True{} : Bool}
  %drop_tl(B, ey(t)) : {ppv(p2, List.drop(&2, Nat, um_tl(A), ex(t)), _) == True{} : Bool}
  v

def ppv_cast_m(+t: List<&2, Step>, +p2: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>, +hd: {Xd.heads_eq(A, B) == True{} : Bool}, r: {ppv(t, um_tl(A), um_tl(B)) == True{} : Bool} & {ppv(p2, List.drop(&2, Nat, um_tl(A), ex(t)), List.drop(&2, Nat, um_tl(B), ey(t))) == True{} : Bool}) ->
  {ppv(SM{} <> t, A, B) == True{} : Bool} & {ppv(p2, List.drop(&2, Nat, A, 1n+ex(t)), List.drop(&2, Nat, B, 1n+ey(t))) == True{} : Bool}:
  match r:
    case (u, v):
      (and_mk(Xd.heads_eq(A, B), ppv(t, um_tl(A), um_tl(B)), hd, u), ppv_cast_m2(t, p2, A, B, v))

def ppv_split(p1: List<&2, Step>, +p2: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>, +e: {ppv(List.append(&2, Step, p1, p2), A, B) == True{} : Bool}) ->
  {ppv(p1, A, B) == True{} : Bool} & {ppv(p2, List.drop(&2, Nat, A, ex(p1)), List.drop(&2, Nat, B, ey(p1))) == True{} : Bool}:
  match p1:
    case Nil{}:
      ({==}, ppv_0(p2, A, B, e))
    case SD{} <> +t:
      ppv_cast_a(t, p2, A, B, ppv_split(t, p2, um_tl(A), B, e))
    case SI{} <> +t:
      ppv_cast_b(t, p2, A, B, ppv_split(t, p2, A, um_tl(B), e))
    case SM{} <> +t:
      ppv_cast_m(t, p2, A, B, and_l(Xd.heads_eq(A, B), ppv(List.append(&2, Step, t, p2), um_tl(A), um_tl(B)), e), ppv_split(t, p2, um_tl(A), um_tl(B), and_r(Xd.heads_eq(A, B), ppv(List.append(&2, Step, t, p2), um_tl(A), um_tl(B)), e)))

def all_sm(+t: List<&2, Step>, e: {pc(t) == 0n : Nat}) -> {t == reps(List.length(&2, Step, t), SM{}, Nil{}) : List<&2, Step>}:
  match t:
    case Nil{}:
      {==}
    case SD{} <> r:
      absurd({t == reps(List.length(&2, Step, t), SM{}, Nil{}) : List<&2, Step>}, nz_empty(pc(r), e))
    case SI{} <> r:
      absurd({t == reps(List.length(&2, Step, t), SM{}, Nil{}) : List<&2, Step>}, nz_empty(pc(r), e))
    case SM{} <> +r:
      Equal.cong(List<&2, Step>, List<&2, Step>, z => SM{} <> z, r, reps(List.length(&2, Step, r), SM{}, Nil{}), all_sm(r, e))

def st(b: Bool) -> Step:
  match b:
    case True{}:
      SD{}
    case False{}:
      SI{}

def PDec(+q: List<&2, Step>) -> Type:
  &q0:List<&2, Step> -> &b:Bool -> &l:Nat -> {q == List.append(&2, Step, q0, st(b) <> reps(l, SM{}, Nil{})) : List<&2, Step>}

def pd_cons(+h: Step, -t: List<&2, Step>, p: PDec(t)) -> PDec(h <> t):
  match p:
    case (q0, (b, (l, e))):
      (h <> q0, (b, (l, Equal.cong(List<&2, Step>, List<&2, Step>, r => h <> r, t, List.append(&2, Step, q0, st(b) <> reps(l, SM{}, Nil{})), e))))

def pdec_nil(+j: Step, +t: List<&2, Step>, +b: Bool, ec: {pc(t) == 0n : Nat}, eb: {st(b) == j : Step}) -> {j <> t == List.append(&2, Step, Nil{}, st(b) <> reps(List.length(&2, Step, t), SM{}, Nil{})) : List<&2, Step>}:
  %sy(Step, st(b), j, eb) : {j <> t == _ <> reps(List.length(&2, Step, t), SM{}, Nil{}) : List<&2, Step>}
  Equal.cong(List<&2, Step>, List<&2, Step>, z => j <> z, t, reps(List.length(&2, Step, t), SM{}, Nil{}), all_sm(t, ec))

def pdec_e(c: Nat, +j: Step, +t: List<&2, Step>, +b: Bool, ec: {pc(t) == c : Nat}, ih: @p:Nat -> {pc(t) == 1n+p : Nat} -> PDec(t), eb: {st(b) == j : Step}) -> PDec(j <> t):
  match c:
    case 0n:
      (Nil{}, (b, (List.length(&2, Step, t), pdec_nil(j, t, b, ec, eb))))
    case 1n+p:
      pd_cons(j, t, ih(p, ec))

def pdec(+q: List<&2, Step>, +j: Nat, +e: {pc(q) == 1n+j : Nat}) -> PDec(q):
  match q:
    case Nil{}:
      absurd(PDec(Nil{}), zn_empty(j, e))
    case SD{} <> +t:
      pdec_e(pc(t), SD{}, t, True{}, {==}, pp => h => pdec(t, pp, h), {==})
    case SI{} <> +t:
      pdec_e(pc(t), SI{}, t, False{}, {==}, pp => h => pdec(t, pp, h), {==})
    case SM{} <> +t:
      pd_cons(SM{}, t, pdec(t, j, e))

# A matching prefix of real lines is a match in the lookup tables.
def sfm_tail(+rest: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>, +x: Nat, +y: Nat, +lA: {Nat.is_lt(x, List.length(&2, Nat, A)) == True{} : Bool}, +lB: {Nat.is_lt(y, List.length(&2, Nat, B)) == True{} : Bool},
  e: {ppv(rest, um_tl(List.drop(&2, Nat, A, x)), um_tl(List.drop(&2, Nat, B, y))) == True{} : Bool}) ->
  {ppv(rest, List.drop(&2, Nat, A, Nat.add(x, 1n)), List.drop(&2, Nat, B, Nat.add(y, 1n))) == True{} : Bool}:
  %sy(Nat, Nat.add(x, 1n), 1n+x, add1(x)) : {ppv(rest, List.drop(&2, Nat, A, _), List.drop(&2, Nat, B, Nat.add(y, 1n))) == True{} : Bool}
  %sy(Nat, Nat.add(y, 1n), 1n+y, add1(y)) : {ppv(rest, List.drop(&2, Nat, A, 1n+x), List.drop(&2, Nat, B, _)) == True{} : Bool}
  %Equal.cong(List<&2, Nat>, List<&2, Nat>, z => um_tl(z), List.drop(&2, Nat, A, x), nth(A, x) <> List.drop(&2, Nat, A, 1n+x), drop_cons(A, x, lA)) : {ppv(rest, _, List.drop(&2, Nat, B, 1n+y)) == True{} : Bool}
  %Equal.cong(List<&2, Nat>, List<&2, Nat>, z => um_tl(z), List.drop(&2, Nat, B, y), nth(B, y) <> List.drop(&2, Nat, B, 1n+y), drop_cons(B, y, lB)) : {ppv(rest, um_tl(List.drop(&2, Nat, A, x)), _) == True{} : Bool}
  e

def sfm_head(+A: List<&2, Nat>, +B: List<&2, Nat>, +x: Nat, +y: Nat, +lA: {Nat.is_lt(x, List.length(&2, Nat, A)) == True{} : Bool}, +lB: {Nat.is_lt(y, List.length(&2, Nat, B)) == True{} : Bool}, e: {Xd.heads_eq(List.drop(&2, Nat, A, x), List.drop(&2, Nat, B, y)) == True{} : Bool}) ->
  {Nat.is_eq(nth(A, x), nth(B, y)) == True{} : Bool}:
  %drop_cons(A, x, lA) : {Xd.heads_eq(_, nth(B, y) <> List.drop(&2, Nat, B, 1n+y)) == True{} : Bool}
  %drop_cons(B, y, lB) : {Xd.heads_eq(List.drop(&2, Nat, A, x), _) == True{} : Bool}
  e

def sfm_ppv(+l: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +n: Nat, +m: Nat, -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +x: Nat, +y: Nat,
  +hx: {Nat.is_le(Nat.add(x, l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(y, l), m) == True{} : Bool}, +e: {ppv(reps(l, SM{}, Nil{}), List.drop(&2, Nat, A, x), List.drop(&2, Nat, B, y)) == True{} : Bool}) ->
  {sf_match(l, ta, ha, tb, hb, x, y) == True{} : Bool}:
  match l:
    case 0n:
      {==}
    case 1n+p:
      +hax = {sf_head_bound(x, p, n, hx) : {Nat.is_lt(x, n) == True{} : Bool}}
      +hay = {sf_head_bound(y, p, m, hy) : {Nat.is_lt(y, m) == True{} : Bool}}
      +lA = {nc_cast2(x, n, List.length(&2, Nat, A), w_len(ta, ha, A, n, P, wa), hax) : {Nat.is_lt(x, List.length(&2, Nat, A)) == True{} : Bool}}
      +lB = {nc_cast2(y, m, List.length(&2, Nat, B), w_len(tb, hb, B, m, Q, wb), hay) : {Nat.is_lt(y, List.length(&2, Nat, B)) == True{} : Bool}}
      +DA = List.drop(&2, Nat, A, x)
      +DB = List.drop(&2, Nat, B, y)
      +rest = reps(p, SM{}, Nil{})
      and_mk(sf_eq(ta, ha, tb, hb, x, y), sf_match(p, ta, ha, tb, hb, Nat.add(x, 1n), Nat.add(y, 1n)),
        Equal.trans(Bool, sf_eq(ta, ha, tb, hb, x, y), Nat.is_eq(nth(A, x), nth(B, y)), True{}, sf_lookup_eq(ta, ha, tb, hb, A, B, n, m, P, Q, wa, wb, x, y, hax, hay), sfm_head(A, B, x, y, lA, lB, and_l(Xd.heads_eq(DA, DB), ppv(rest, um_tl(DA), um_tl(DB)), e))),
        sfm_ppv(p, ta, ha, tb, hb, A, B, n, m, P, Q, wa, wb, Nat.add(x, 1n), Nat.add(y, 1n), sf_tail_bound(x, p, n, hx), sf_tail_bound(y, p, m, hy), sfm_tail(rest, A, B, x, y, lA, lB, and_r(Xd.heads_eq(DA, DB), ppv(rest, um_tl(DA), um_tl(DB)), e))))

def le_min(+c: Nat, +a: Nat, +b: Nat, h1: {Nat.is_le(c, a) == True{} : Bool}, h2: {Nat.is_le(c, b) == True{} : Bool}) -> {Nat.is_le(c, Nat.min(a, b)) == True{} : Bool}:
  match c a b:
    case 0n _ _:
      le_zero(Nat.min(a, b))
    case 1n+p 0n _:
      ex_ft({Nat.is_le(1n+p, Nat.min(0n, b)) == True{} : Bool}, h1)
    case 1n+p 1n+q 0n:
      ex_ft({Nat.is_le(1n+p, Nat.min(1n+q, 0n)) == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+r:
      le_min(p, q, r, h1, h2)

def vg_b(+x1: Nat, +del: Nat, +l: Nat, +n: Nat, +dl: {Nat.is_le(del, l) == True{} : Bool}, h: {Nat.is_le(Nat.add(x1, l), n) == True{} : Bool}) -> {Nat.is_le(Nat.add(Nat.add(x1, del), Nat.sub(l, del)), n) == True{} : Bool}:
  %sy(Nat, Nat.add(Nat.add(x1, del), Nat.sub(l, del)), Nat.add(x1, Nat.add(del, Nat.sub(l, del))), add_assoc(x1, del, Nat.sub(l, del))) : {Nat.is_le(_, n) == True{} : Bool}
  %sy(Nat, Nat.add(del, Nat.sub(l, del)), l, add_sub(del, l, dl)) : {Nat.is_le(Nat.add(x1, _), n) == True{} : Bool}
  h

def vg_fuel.go(c: Bool, +l: Nat, +del: Nat, +x1: Nat, +y1: Nat, +n: Nat, +m: Nat, +ec: {Nat.is_le(l, del) == c : Bool}, +hx: {Nat.is_le(Nat.add(x1, l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(y1, l), m) == True{} : Bool}) ->
  {Nat.is_le(l, Nat.add(del, kf_fuel(n, m, Nat.add(x1, del), Nat.add(y1, del)))) == True{} : Bool}:
  match c:
    case True{}:
      le_trans(l, del, Nat.add(del, kf_fuel(n, m, Nat.add(x1, del), Nat.add(y1, del))), ec, le_add_r(del, kf_fuel(n, m, Nat.add(x1, del), Nat.add(y1, del))))
    case False{}:
      +dl = {le_down(del, l, le_of_lt(del, l, sf_not_le(l, del, ec))) : {Nat.is_le(del, l) == True{} : Bool}}
      %add_sub(del, l, dl) : {Nat.is_le(_, Nat.add(del, kf_fuel(n, m, Nat.add(x1, del), Nat.add(y1, del)))) == True{} : Bool}
      le_mono(del, del, Nat.sub(l, del), kf_fuel(n, m, Nat.add(x1, del), Nat.add(y1, del)), le_refl(del),
        le_min(Nat.sub(l, del), Nat.sub(n, Nat.add(x1, del)), Nat.sub(m, Nat.add(y1, del)),
          sub_le_r(Nat.add(x1, del), Nat.sub(l, del), n, vg_b(x1, del, l, n, dl, hx)),
          sub_le_r(Nat.add(y1, del), Nat.sub(l, del), m, vg_b(y1, del, l, m, dl, hy))))

def vg_hd(+x1: Nat, +y1: Nat, +del: Nat, +z: Nat, +D: Nat, hd: {Nat.add(x1, z) == Nat.add(D, y1) : Nat}) -> {Nat.add(Nat.add(x1, del), z) == Nat.add(D, Nat.add(y1, del)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(x1, del), z), Nat.add(x1, Nat.add(del, z)), Nat.add(D, Nat.add(y1, del)), add_assoc(x1, del, z),
    Equal.trans(Nat, Nat.add(x1, Nat.add(del, z)), Nat.add(x1, Nat.add(z, del)), Nat.add(D, Nat.add(y1, del)), Equal.cong(Nat, Nat, w => Nat.add(x1, w), Nat.add(del, z), Nat.add(z, del), add_comm(del, z)),
      Equal.trans(Nat, Nat.add(x1, Nat.add(z, del)), Nat.add(Nat.add(x1, z), del), Nat.add(D, Nat.add(y1, del)), sy(Nat, Nat.add(Nat.add(x1, z), del), Nat.add(x1, Nat.add(z, del)), add_assoc(x1, z, del)),
        Equal.trans(Nat, Nat.add(Nat.add(x1, z), del), Nat.add(Nat.add(D, y1), del), Nat.add(D, Nat.add(y1, del)), Equal.cong(Nat, Nat, w => Nat.add(w, del), Nat.add(x1, z), Nat.add(D, y1), hd), add_assoc(D, y1, del)))))

def val_core(+l: Nat, +del: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +x1: Nat, +y1: Nat, +hx: {Nat.is_le(Nat.add(x1, l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(y1, l), m) == True{} : Bool}, +sm: {sf_match(l, ta, ha, tb, hb, x1, y1) == True{} : Bool}) ->
  {Nat.is_le(l, Nat.add(del, Xd.slide_f(kf_fuel(n, m, Nat.add(x1, del), Nat.add(y1, del)), ta, ha, tb, hb, Nat.add(x1, del), Nat.add(y1, del), 0n, sf_eq(ta, ha, tb, hb, Nat.add(x1, del), Nat.add(y1, del))))) == True{} : Bool}:
  +xv = Nat.add(x1, del)
  +yv = Nat.add(y1, del)
  +r = kf_fuel(n, m, xv, yv)
  %sy(Nat, Xd.slide_f(r, ta, ha, tb, hb, xv, yv, 0n, sf_eq(ta, ha, tb, hb, xv, yv)), sf_len(r, ta, ha, tb, hb, xv, yv, sf_eq(ta, ha, tb, hb, xv, yv)), sf_acc(r, ta, ha, tb, hb, xv, yv, 0n, sf_eq(ta, ha, tb, hb, xv, yv))) : {Nat.is_le(l, Nat.add(del, _)) == True{} : Bool}
  sf_shift_bound(Nat.is_le(l, del), del, r, ta, ha, tb, hb, x1, y1, l, {==}, vg_fuel.go(Nat.is_le(l, del), l, del, x1, y1, n, m, {==}, hx, hy), sm)

def val_c2(+x1: Nat, +l: Nat, +del: Nat, +SL: Nat, c: {Nat.is_le(l, Nat.add(del, SL)) == True{} : Bool}) -> {Nat.is_le(Nat.add(x1, l), Nat.add(Nat.add(x1, del), SL)) == True{} : Bool}:
  %sy(Nat, Nat.add(Nat.add(x1, del), SL), Nat.add(x1, Nat.add(del, SL)), add_assoc(x1, del, SL)) : {Nat.is_le(Nat.add(x1, l), _) == True{} : Bool}
  le_mono(x1, x1, l, Nat.add(del, SL), le_refl(x1), c)

def val_ge(+lo: Nat, +hi: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +D: Nat, +x1: Nat, +y1: Nat, +l: Nat, +hs: {Nat.is_le(Nat.add(bb, x1), kf_step(lo, hi)) == True{} : Bool}, +hd: {Nat.add(x1, z) == Nat.add(D, y1) : Nat},
  +sm: {sf_match(l, ta, ha, tb, hb, x1, y1) == True{} : Bool}, +hx: {Nat.is_le(Nat.add(x1, l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(y1, l), m) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(bb, Nat.add(x1, l)), kf_value(lo, hi, ta, ha, tb, hb, n, m, z, bb, D)) == True{} : Bool}:
  +v = kf_step(lo, hi)
  +N0 = Nat.add(bb, x1)
  +del = Nat.sub(v, N0)
  +xv = Nat.add(x1, del)
  +yv = Nat.add(y1, del)
  +SL = Xd.slide_f(kf_fuel(n, m, xv, yv), ta, ha, tb, hb, xv, yv, 0n, sf_eq(ta, ha, tb, hb, xv, yv))
  %sy(Nat, kf_value(lo, hi, ta, ha, tb, hb, n, m, z, bb, D), Nat.add(bb, Nat.add(xv, SL)), kf_value_unbias(lo, hi, ta, ha, tb, hb, n, m, z, bb, D, xv, yv,
    Equal.trans(Nat, kf_step(lo, hi), Nat.add(N0, del), Nat.add(bb, xv), sy(Nat, Nat.add(N0, del), kf_step(lo, hi), add_sub(N0, v, hs)), add_assoc(bb, x1, del)),
    vg_hd(x1, y1, del, z, D, hd))) : {Nat.is_le(Nat.add(bb, Nat.add(x1, l)), _) == True{} : Bool}
  le_mono(bb, bb, Nat.add(x1, l), Nat.add(xv, SL), le_refl(bb), val_c2(x1, l, del, SL, val_core(l, del, ta, ha, tb, hb, n, m, x1, y1, hx, hy, sm)))

# Index form of one scan
# ----------------------

def gn(L: List<&2, Nat>, +i: Nat, +s: Nat) -> Nat:
  match L i:
    case Nil{} _:
      s
    case h <> _ 0n:
      h
    case _ <> t 1n+p:
      gn(t, p, s)

def hip(i: Nat, L: List<&2, Nat>, hi: Nat, +s: Nat) -> Nat:
  match i:
    case 0n:
      hi
    case 1n+p:
      gn(L, p, s)

def hip_gn(+q: Nat, +t: List<&2, Nat>, +lo: Nat, +s: Nat) -> {hip(q, t, lo, s) == gn(lo <> t, q, s) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+r:
      {==}

def hip_nil(+q: Nat, +s: Nat) -> {hip(q, Nil{}, s, s) == s : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+r:
      {==}

def sub2(+d: Nat, +X: Nat) -> {Nat.sub(Nat.sub(d, 2n), X) == Nat.sub(d, 2n+X) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      match p:
        case 0n:
          {==}
        case 1n+r:
          %sy(Nat, Nat.sub(r, 0n), r, sub_zero(r)) : {Nat.sub(_, X) == Nat.sub(r, X) : Nat}
          {==}

def kv_at(+c: Nat, +lo_list: List<&2, Nat>, +sent: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +d: Nat, +hi: Nat, +i: Nat, lt: {Nat.is_lt(i, c) == True{} : Bool}) ->
  {gn(kf_values(c, lo_list, sent, ta, ha, tb, hb, n, m, z, bb, d, hi), i, sent) == kf_value(gn(lo_list, i, sent), hip(i, lo_list, hi, sent), ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, Nat.double(i))) : Nat}:
  match c lo_list i:
    case 0n _ _:
      ex_ft({gn(kf_values(0n, lo_list, sent, ta, ha, tb, hb, n, m, z, bb, d, hi), i, sent) == kf_value(gn(lo_list, i, sent), hip(i, lo_list, hi, sent), ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, Nat.double(i))) : Nat}, lt_zero_false(i, lt))
    case 1n+p Nil{} 0n:
      %sy(Nat, Nat.sub(d, 0n), d, sub_zero(d)) : {kf_value(sent, hi, ta, ha, tb, hb, n, m, z, bb, d) == kf_value(sent, hi, ta, ha, tb, hb, n, m, z, bb, _) : Nat}
      {==}
    case 1n+p Nil{} 1n+q:
      %hip_nil(q, sent) : {gn(kf_values(p, Nil{}, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), sent), q, sent) == kf_value(sent, _, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n+Nat.double(q))) : Nat}
      %sub2(d, Nat.double(q)) : {gn(kf_values(p, Nil{}, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), sent), q, sent) == kf_value(sent, hip(q, Nil{}, sent, sent), ta, ha, tb, hb, n, m, z, bb, _) : Nat}
      kv_at(p, Nil{}, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), sent, q, lt)
    case 1n+p +lo <> +t 0n:
      %sy(Nat, Nat.sub(d, 0n), d, sub_zero(d)) : {kf_value(lo, hi, ta, ha, tb, hb, n, m, z, bb, d) == kf_value(lo, hi, ta, ha, tb, hb, n, m, z, bb, _) : Nat}
      {==}
    case 1n+p +lo <> +t 1n+q:
      %hip_gn(q, t, lo, sent) : {gn(kf_values(p, t, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), lo), q, sent) == kf_value(gn(t, q, sent), _, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n+Nat.double(q))) : Nat}
      %sub2(d, Nat.double(q)) : {gn(kf_values(p, t, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), lo), q, sent) == kf_value(gn(t, q, sent), hip(q, t, lo, sent), ta, ha, tb, hb, n, m, z, bb, _) : Nat}
      kv_at(p, t, sent, ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, 2n), lo, q, lt)

def fnew(c: Nat, expand: Bool, L: List<&2, Nat>, +sent: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +d: Nat) -> List<&2, Nat>:
  match expand L:
    case True{} xs:
      kf_values(c, xs, sent, ta, ha, tb, hb, n, m, z, bb, d, sent)
    case False{} h <> t:
      kf_values(c, t, sent, ta, ha, tb, hb, n, m, z, bb, d, h)
    case False{} Nil{}:
      kf_values(c, Nil{}, sent, ta, ha, tb, hb, n, m, z, bb, d, sent)

def fstart_ok(+c: Nat, +expand: Bool, +L: List<&2, Nat>, +sent: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +d: Nat) -> {List.reverse(&2, Nat, scan_values(Xd.fstart(c, expand, L, sent, ta, ha, tb, hb, n, m, z, bb, d))) == fnew(c, expand, L, sent, ta, ha, tb, hb, n, m, z, bb, d) : List<&2, Nat>}:
  match expand L:
    case True{} +xs:
      kf_scan_order(c, xs, sent, ta, ha, tb, hb, n, m, z, bb, d, sent, False{})
    case False{} +h <> +t:
      kf_scan_order(c, t, sent, ta, ha, tb, hb, n, m, z, bb, d, h, False{})
    case False{} Nil{}:
      kf_scan_order(c, Nil{}, sent, ta, ha, tb, hb, n, m, z, bb, d, sent, False{})

def LOx(expand: Bool, L: List<&2, Nat>, +i: Nat, +s: Nat) -> Nat:
  match expand L:
    case True{} xs:
      gn(xs, i, s)
    case False{} _ <> t:
      gn(t, i, s)
    case False{} Nil{}:
      gn(Nil{}, i, s)

def HIx(expand: Bool, L: List<&2, Nat>, +i: Nat, +s: Nat) -> Nat:
  match expand L:
    case True{} xs:
      hip(i, xs, s, s)
    case False{} h <> t:
      hip(i, t, h, s)
    case False{} Nil{}:
      hip(i, Nil{}, s, s)

def new_at(expand: Bool, L: List<&2, Nat>, c: Nat, +sent: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +d: Nat, +i: Nat, lt: {Nat.is_lt(i, c) == True{} : Bool}) ->
  {gn(fnew(c, expand, L, sent, ta, ha, tb, hb, n, m, z, bb, d), i, sent) == kf_value(LOx(expand, L, i, sent), HIx(expand, L, i, sent), ta, ha, tb, hb, n, m, z, bb, Nat.sub(d, Nat.double(i))) : Nat}:
  match expand L:
    case True{} xs:
      kv_at(c, xs, sent, ta, ha, tb, hb, n, m, z, bb, d, sent, i, lt)
    case False{} h <> t:
      kv_at(c, t, sent, ta, ha, tb, hb, n, m, z, bb, d, h, i, lt)
    case False{} Nil{}:
      kv_at(c, Nil{}, sent, ta, ha, tb, hb, n, m, z, bb, d, sent, i, lt)

# Forward dominance: one iteration
# --------------------------------

def add_2(+g: Nat, +X: Nat) -> {Nat.add(g, 2n+X) == 2n+Nat.add(g, X) : Nat}:
  Equal.trans(Nat, Nat.add(g, 2n+X), 1n+Nat.add(g, 1n+X), 2n+Nat.add(g, X), add_succ(g, 1n+X), Equal.cong(Nat, Nat, w => 1n+w, Nat.add(g, 1n+X), 1n+Nat.add(g, X), add_succ(g, X)))

def le_succ_false(a: Nat) -> {Nat.is_le(1n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      le_succ_false(p)

def tf_of(-A: Type, -a: Bool, e1: {a == True{} : Bool}, e2: {a == False{} : Bool}) -> A:
  ex_tf(A, Equal.trans(Bool, True{}, a, False{}, Equal.sym(Bool, a, True{}, e1), e2))

def no_grow(-A: Type, +a: Nat, h: {Nat.is_le(1n+a, a) == True{} : Bool}) -> A:
  tf_of(A, Nat.is_le(1n+a, a), h, le_succ_false(a))

def sum_double(+k: Nat, +i: Nat) -> {Nat.double(Nat.add(k, i)) == Nat.add(Nat.double(k), Nat.double(i)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, w => 2n+w, Nat.double(Nat.add(p, i)), Nat.add(Nat.double(p), Nat.double(i)), sum_double(p, i))

def sub_r(+D: Nat, +X: Nat) -> {Nat.sub(Nat.add(D, X), X) == D : Nat}:
  %sy(Nat, Nat.add(D, X), Nat.add(X, D), add_comm(D, X)) : {Nat.sub(_, X) == D : Nat}
  sub_of_add(X, D)

def lt_span(+lo: Nat, +k: Nat, +i: Nat, +top: Nat, +D: Nat, hB: {Nat.add(lo, Nat.double(k)) == D : Nat}, hP: {Nat.add(D, Nat.double(i)) == top : Nat}) -> {Nat.is_lt(i, Xd.span(lo, top)) == True{} : Bool}:
  +Sm = Nat.add(k, i)
  +F = Nat.add(lo, Nat.double(Sm))
  +etop = {Equal.trans(Nat, F, Nat.add(lo, Nat.add(Nat.double(k), Nat.double(i))), top,
    Equal.cong(Nat, Nat, w => Nat.add(lo, w), Nat.double(Sm), Nat.add(Nat.double(k), Nat.double(i)), sum_double(k, i)),
    Equal.trans(Nat, Nat.add(lo, Nat.add(Nat.double(k), Nat.double(i))), Nat.add(Nat.add(lo, Nat.double(k)), Nat.double(i)), top,
      sy(Nat, Nat.add(Nat.add(lo, Nat.double(k)), Nat.double(i)), Nat.add(lo, Nat.add(Nat.double(k), Nat.double(i))), add_assoc(lo, Nat.double(k), Nat.double(i))),
      Equal.trans(Nat, Nat.add(Nat.add(lo, Nat.double(k)), Nat.double(i)), Nat.add(D, Nat.double(i)), top, Equal.cong(Nat, Nat, w => Nat.add(w, Nat.double(i)), Nat.add(lo, Nat.double(k)), D, hB), hP))) : {F == top : Nat}}
  %etop : {Nat.is_lt(i, Xd.span(lo, _)) == True{} : Bool}
  %sy(Bool, Nat.is_le(lo, F), True{}, le_add_r(lo, Nat.double(Sm))) : {Nat.is_lt(i, Xd.nat_pick(_, Nat.add(Nat.div(Nat.sub(F, lo), 2n), 1n), 0n)) == True{} : Bool}
  %sy(Nat, Nat.sub(F, lo), Nat.double(Sm), sub_of_add(lo, Nat.double(Sm))) : {Nat.is_lt(i, Nat.add(Nat.div(_, 2n), 1n)) == True{} : Bool}
  %sy(Nat, Nat.div(Nat.double(Sm), 2n), Sm, div2(Sm)) : {Nat.is_lt(i, Nat.add(_, 1n)) == True{} : Bool}
  %sy(Nat, Nat.add(Sm, 1n), 1n+Sm, add1(Sm)) : {Nat.is_lt(i, _) == True{} : Bool}
  lt_of_le(i, 1n+Sm, le_add_l(k, i))

def DomR(+x: Nat, +y: Nat, +L: List<&2, Nat>, +top: Nat, +fmin: Nat, +s: Nat, +z: Nat, +bb: Nat) -> Type:
  &D:Nat -> &i:Nat -> &k:Nat -> ({Nat.add(x, z) == Nat.add(D, y) : Nat} & ({Nat.add(D, Nat.double(i)) == top : Nat} & ({Nat.add(fmin, Nat.double(k)) == D : Nat} & {Nat.is_le(Nat.add(bb, x), gn(L, i, s)) == True{} : Bool})))

def s_lo(+lo: Nat, +hi: Nat, +bb: Nat, +x0: Nat, V: {Nat.is_le(Nat.add(bb, x0), lo) == True{} : Bool}) -> {Nat.is_le(Nat.add(bb, 1n+x0), kf_step(lo, hi)) == True{} : Bool}:
  %sy(Nat, kf_step(lo, hi), Nat.max(Nat.add(lo, 1n), hi), kf_choice(lo, hi)) : {Nat.is_le(Nat.add(bb, 1n+x0), _) == True{} : Bool}
  %sy(Nat, Nat.add(bb, 1n+x0), 1n+Nat.add(bb, x0), add_succ(bb, x0)) : {Nat.is_le(_, Nat.max(Nat.add(lo, 1n), hi)) == True{} : Bool}
  le_trans(1n+Nat.add(bb, x0), Nat.add(lo, 1n), Nat.max(Nat.add(lo, 1n), hi), cast_right(1n+Nat.add(bb, x0), Nat.add(lo, 1n), 1n+lo, sy(Nat, Nat.add(lo, 1n), 1n+lo, add1(lo)), V), ge_le(Nat.max(Nat.add(lo, 1n), hi), Nat.add(lo, 1n), Nat.max_ge_l(Nat.add(lo, 1n), hi)))

def s_hi(+lo: Nat, +hi: Nat, +bb: Nat, +x0: Nat, V: {Nat.is_le(Nat.add(bb, x0), hi) == True{} : Bool}) -> {Nat.is_le(Nat.add(bb, x0), kf_step(lo, hi)) == True{} : Bool}:
  %sy(Nat, kf_step(lo, hi), Nat.max(Nat.add(lo, 1n), hi), kf_choice(lo, hi)) : {Nat.is_le(Nat.add(bb, x0), _) == True{} : Bool}
  le_trans(Nat.add(bb, x0), hi, Nat.max(Nat.add(lo, 1n), hi), V, ge_le(Nat.max(Nat.add(lo, 1n), hi), hi, Nat.max_ge_r(Nat.add(lo, 1n), hi)))

def le_ge(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_ge(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      ex_ft({Nat.is_ge(0n, 1n+p) == True{} : Bool}, h)
    case 1n+p 1n+q:
      le_ge(p, q, h)

def s_nil(-A: Type, +bb: Nat, +x0: Nat, +s: Nat, hs: {Nat.is_lt(s, bb) == True{} : Bool}, V: {Nat.is_le(Nat.add(bb, x0), s) == True{} : Bool}) -> A:
  lt_ge_clash(A, s, bb, hs, le_ge(bb, s, le_trans(bb, Nat.add(bb, x0), s, le_add_r(bb, x0), V)))

def cancel_l(+a: Nat, +b: Nat, +c: Nat, e: {Nat.add(a, b) == Nat.add(a, c) : Nat}) -> {b == c : Nat}:
  add_cancel(a, b, c, e)

def top_ab2(+x0: Nat, +n: Nat, +y0: Nat, e1: {x0 == Nat.add(n, y0) : Nat}, h: {Nat.is_le(1n+x0, n) == True{} : Bool}) -> {Nat.is_le(1n+n, n) == True{} : Bool}:
  le_trans(1n+n, 1n+Nat.add(n, y0), n, le_add_r(n, y0), cast_le(1n+Nat.add(n, y0), 1n+x0, n, Equal.cong(Nat, Nat, w => 1n+w, x0, Nat.add(n, y0), e1), h))

def top_absurd(-R: Type, +x0: Nat, +z: Nat, +n: Nat, +y0: Nat, E: {Nat.add(x0, z) == Nat.add(Nat.add(n, z), y0) : Nat}, h: {Nat.is_le(1n+x0, n) == True{} : Bool}) -> R:
  +e1 = {cancel_l(z, x0, Nat.add(n, y0),
      Equal.trans(Nat, Nat.add(z, x0), Nat.add(x0, z), Nat.add(z, Nat.add(n, y0)), add_comm(z, x0),
        Equal.trans(Nat, Nat.add(x0, z), Nat.add(Nat.add(n, z), y0), Nat.add(z, Nat.add(n, y0)), E,
          Equal.trans(Nat, Nat.add(Nat.add(n, z), y0), Nat.add(n, Nat.add(z, y0)), Nat.add(z, Nat.add(n, y0)), add_assoc(n, z, y0), kf_add_swap(n, z, y0))))) : {x0 == Nat.add(n, y0) : Nat}}
  no_grow(R, n, top_ab2(x0, n, y0, e1, h))

# Forward dominance: index moves
# ------------------------------

def eh_t(+top: Nat, +d: Nat, he: {Nat.is_lt(top, d) == True{} : Bool}) -> {Xd.edge_hi(top, d) == Nat.add(top, 1n) : Nat}:
  Equal.cong(Bool, Nat, b => Xd.nat_pick(b, Nat.add(top, 1n), Nat.sub(top, 1n)), Nat.is_lt(top, d), True{}, he)

def eh_f(+top: Nat, +d: Nat, he: {Nat.is_lt(top, d) == False{} : Bool}) -> {Xd.edge_hi(top, d) == Nat.sub(top, 1n) : Nat}:
  Equal.cong(Bool, Nat, b => Xd.nat_pick(b, Nat.add(top, 1n), Nat.sub(top, 1n)), Nat.is_lt(top, d), False{}, he)

def top_tt(+D0: Nat, +X: Nat, +top: Nat, hP: {Nat.add(D0, X) == top : Nat}) -> {Nat.add(1n+D0, X) == Nat.add(top, 1n) : Nat}:
  Equal.trans(Nat, 1n+Nat.add(D0, X), 1n+top, Nat.add(top, 1n), Equal.cong(Nat, Nat, w => 1n+w, Nat.add(D0, X), top, hP), sy(Nat, Nat.add(top, 1n), 1n+top, add1(top)))

def top_tf(+D: Nat, +X: Nat, +top: Nat, hP: {Nat.add(1n+D, X) == top : Nat}) -> {Nat.add(D, 2n+X) == Nat.add(top, 1n) : Nat}:
  Equal.trans(Nat, Nat.add(D, 2n+X), 2n+Nat.add(D, X), Nat.add(top, 1n), add_2(D, X),
    Equal.trans(Nat, 2n+Nat.add(D, X), 1n+top, Nat.add(top, 1n), Equal.cong(Nat, Nat, w => 1n+w, 1n+Nat.add(D, X), top, hP), sy(Nat, Nat.add(top, 1n), 1n+top, add1(top))))

def top_ft(+D0: Nat, +X: Nat, +top: Nat, hP: {Nat.add(D0, 2n+X) == top : Nat}) -> {Nat.add(1n+D0, X) == Nat.sub(top, 1n) : Nat}:
  Equal.cong(Nat, Nat, w => Nat.sub(w, 1n), 2n+Nat.add(D0, X), top, Equal.trans(Nat, 2n+Nat.add(D0, X), Nat.add(D0, 2n+X), top, sy(Nat, Nat.add(D0, 2n+X), 2n+Nat.add(D0, X), add_2(D0, X)), hP))

def top_ff(+D: Nat, +X: Nat, +top: Nat, hP: {Nat.add(1n+D, X) == top : Nat}) -> {Nat.add(D, X) == Nat.sub(top, 1n) : Nat}:
  Equal.trans(Nat, Nat.add(D, X), Nat.sub(Nat.add(D, X), 0n), Nat.sub(top, 1n), sy(Nat, Nat.sub(Nat.add(D, X), 0n), Nat.add(D, X), sub_zero(Nat.add(D, X))), Equal.cong(Nat, Nat, w => Nat.sub(w, 1n), 1n+Nat.add(D, X), top, hP))

def le_nlt_eq(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, e: {Nat.is_lt(a, b) == False{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      ex_tf({0n == 1n+q : Nat}, e)
    case 1n+p 0n:
      ex_ft({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, w => 1n+w, p, q, le_nlt_eq(p, q, h, e))

def eD0(+D0: Nat, +top: Nat, hP: {Nat.add(D0, 0n) == top : Nat}) -> {D0 == top : Nat}:
  Equal.trans(Nat, D0, Nat.add(D0, 0n), top, sy(Nat, Nat.add(D0, 0n), D0, add_zero(D0)), hP)

def TP(+e: Bool, +L: List<&2, Nat>, +s: Nat, +bb: Nat, +D: Nat, +x1: Nat, +top: Nat) -> Type:
  &i:Nat -> ({Nat.add(D, Nat.double(i)) == top : Nat} & {Nat.is_le(Nat.add(bb, x1), kf_step(LOx(e, L, i, s), HIx(e, L, i, s))) == True{} : Bool})

def BT(+lo: Nat, +D: Nat) -> Type:
  &k:Nat -> {Nat.add(lo, Nat.double(k)) == D : Nat}

def top_dp(+p: Nat, +h: Nat, +t: List<&2, Nat>, +top: Nat, +D0: Nat, +x0: Nat, +bb: Nat, +s: Nat, hP: {Nat.add(D0, 2n+Nat.double(p)) == top : Nat}, V: {Nat.is_le(Nat.add(bb, x0), gn(t, p, s)) == True{} : Bool}) ->
  TP(False{}, h <> t, s, bb, 1n+D0, 1n+x0, Nat.sub(top, 1n)):
  (p, (top_ft(D0, Nat.double(p), top, hP), s_lo(gn(t, p, s), hip(p, t, h, s), bb, x0, V)))

def top_df(L: List<&2, Nat>, i0: Nat, +top: Nat, +n: Nat, +z: Nat, +D0: Nat, +x0: Nat, +y0: Nat, +bb: Nat, +s: Nat, he: {Nat.is_lt(top, Nat.add(n, z)) == False{} : Bool}, htd: {Nat.is_le(top, Nat.add(n, z)) == True{} : Bool},
  hP: {Nat.add(D0, Nat.double(i0)) == top : Nat}, hd: {Nat.add(x0, z) == Nat.add(D0, y0) : Nat}, hnx: {Nat.is_le(1n+x0, n) == True{} : Bool}, hs: {Nat.is_lt(s, bb) == True{} : Bool}, V: {Nat.is_le(Nat.add(bb, x0), gn(L, i0, s)) == True{} : Bool}) ->
  TP(False{}, L, s, bb, 1n+D0, 1n+x0, Nat.sub(top, 1n)):
  match L i0:
    case Nil{} _:
      s_nil(TP(False{}, Nil{}, s, bb, 1n+D0, 1n+x0, Nat.sub(top, 1n)), bb, x0, s, hs, V)
    case h <> t 0n:
      +eT = {le_nlt_eq(top, Nat.add(n, z), htd, he) : {top == Nat.add(n, z) : Nat}}
      +eD = {Equal.trans(Nat, D0, top, Nat.add(n, z), eD0(D0, top, hP), eT) : {D0 == Nat.add(n, z) : Nat}}
      top_absurd(TP(False{}, h <> t, s, bb, 1n+D0, 1n+x0, Nat.sub(top, 1n)), x0, z, n, y0, Equal.trans(Nat, Nat.add(x0, z), Nat.add(D0, y0), Nat.add(Nat.add(n, z), y0), hd, Equal.cong(Nat, Nat, w => Nat.add(w, y0), D0, Nat.add(n, z), eD)), hnx)
    case h <> t 1n+p:
      top_dp(p, h, t, top, D0, x0, bb, s, hP, V)

def top_d(+e: Bool, +L: List<&2, Nat>, +i0: Nat, +top: Nat, +n: Nat, +z: Nat, +D0: Nat, +x0: Nat, +y0: Nat, +bb: Nat, +s: Nat, +he: {Nat.is_lt(top, Nat.add(n, z)) == e : Bool}, htd: {Nat.is_le(top, Nat.add(n, z)) == True{} : Bool},
  hP: {Nat.add(D0, Nat.double(i0)) == top : Nat}, hd: {Nat.add(x0, z) == Nat.add(D0, y0) : Nat}, hnx: {Nat.is_le(1n+x0, n) == True{} : Bool}, hs: {Nat.is_lt(s, bb) == True{} : Bool}, V: {Nat.is_le(Nat.add(bb, x0), gn(L, i0, s)) == True{} : Bool}) ->
  TP(e, L, s, bb, 1n+D0, 1n+x0, Xd.edge_hi(top, Nat.add(n, z))):
  match e:
    case True{}:
      +eh = {eh_t(top, Nat.add(n, z), he) : {Xd.edge_hi(top, Nat.add(n, z)) == Nat.add(top, 1n) : Nat}}
      (i0, (Equal.trans(Nat, Nat.add(1n+D0, Nat.double(i0)), Nat.add(top, 1n), Xd.edge_hi(top, Nat.add(n, z)), top_tt(D0, Nat.double(i0), top, hP), sy(Nat, Xd.edge_hi(top, Nat.add(n, z)), Nat.add(top, 1n), eh)), s_lo(LOx(True{}, L, i0, s), HIx(True{}, L, i0, s), bb, x0, V)))
    case False{}:
      +eh = {eh_f(top, Nat.add(n, z), he) : {Xd.edge_hi(top, Nat.add(n, z)) == Nat.sub(top, 1n) : Nat}}
      %sy(Nat, Xd.edge_hi(top, Nat.add(n, z)), Nat.sub(top, 1n), eh) : TP(False{}, L, s, bb, 1n+D0, 1n+x0, _)
      top_df(L, i0, top, n, z, D0, x0, y0, bb, s, he, htd, hP, hd, hnx, hs, V)

def top_if(L: List<&2, Nat>, +i0: Nat, +top: Nat, +D: Nat, +x0: Nat, +bb: Nat, +s: Nat, hP: {Nat.add(1n+D, Nat.double(i0)) == top : Nat}, hs: {Nat.is_lt(s, bb) == True{} : Bool}, V: {Nat.is_le(Nat.add(bb, x0), gn(L, i0, s)) == True{} : Bool}) ->
  TP(False{}, L, s, bb, D, x0, Nat.sub(top, 1n)):
  match L:
    case Nil{}:
      s_nil(TP(False{}, Nil{}, s, bb, D, x0, Nat.sub(top, 1n)), bb, x0, s, hs, V)
    case +h <> +t:
      (i0, (top_ff(D, Nat.double(i0), top, hP), s_hi(gn(t, i0, s), hip(i0, t, h, s), bb, x0, cast_right(Nat.add(bb, x0), hip(i0, t, h, s), gn(h <> t, i0, s), sy(Nat, hip(i0, t, h, s), gn(h <> t, i0, s), hip_gn(i0, t, h, s)), V))))

def top_i(+e: Bool, +L: List<&2, Nat>, +i0: Nat, +top: Nat, +n: Nat, +z: Nat, +D: Nat, +x0: Nat, +bb: Nat, +s: Nat, +he: {Nat.is_lt(top, Nat.add(n, z)) == e : Bool},
  hP: {Nat.add(1n+D, Nat.double(i0)) == top : Nat}, hs: {Nat.is_lt(s, bb) == True{} : Bool}, V: {Nat.is_le(Nat.add(bb, x0), gn(L, i0, s)) == True{} : Bool}) ->
  TP(e, L, s, bb, D, x0, Xd.edge_hi(top, Nat.add(n, z))):
  match e:
    case True{}:
      +eh = {eh_t(top, Nat.add(n, z), he) : {Xd.edge_hi(top, Nat.add(n, z)) == Nat.add(top, 1n) : Nat}}
      (1n+i0, (Equal.trans(Nat, Nat.add(D, 2n+Nat.double(i0)), Nat.add(top, 1n), Xd.edge_hi(top, Nat.add(n, z)), top_tf(D, Nat.double(i0), top, hP), sy(Nat, Xd.edge_hi(top, Nat.add(n, z)), Nat.add(top, 1n), eh)), s_hi(LOx(True{}, L, 1n+i0, s), gn(L, i0, s), bb, x0, V)))
    case False{}:
      +eh = {eh_f(top, Nat.add(n, z), he) : {Xd.edge_hi(top, Nat.add(n, z)) == Nat.sub(top, 1n) : Nat}}
      %sy(Nat, Xd.edge_hi(top, Nat.add(n, z)), Nat.sub(top, 1n), eh) : TP(False{}, L, s, bb, D, x0, _)
      top_if(L, i0, top, D, x0, bb, s, hP, hs, V)

def bot_d(fmin: Nat, +k0: Nat, +D0: Nat, hf: {Nat.is_le(1n, fmin) == True{} : Bool}, hB: {Nat.add(fmin, Nat.double(k0)) == D0 : Nat}) -> BT(Xd.edge_lo(fmin), 1n+D0):
  match fmin:
    case 0n:
      ex_ft(BT(Xd.edge_lo(0n), 1n+D0), hf)
    case 1n+p:
      match p:
        case 0n:
          (k0, Equal.cong(Nat, Nat, w => 1n+w, 1n+Nat.double(k0), D0, hB))
        case 1n+g:
          (1n+k0, Equal.trans(Nat, 1n+Nat.add(g, 2n+Nat.double(k0)), 3n+Nat.add(g, Nat.double(k0)), 1n+D0, Equal.cong(Nat, Nat, w => 1n+w, Nat.add(g, 2n+Nat.double(k0)), 2n+Nat.add(g, Nat.double(k0)), add_2(g, Nat.double(k0))), Equal.cong(Nat, Nat, w => 1n+w, 2n+Nat.add(g, Nat.double(k0)), D0, hB)))

def bot_i1(k0: Nat, +D: Nat, hD: {Nat.is_le(1n, D) == True{} : Bool}, hB: {Nat.double(k0) == D : Nat}) -> BT(2n, D):
  match k0:
    case 0n:
      ex_tf(BT(2n, D), Equal.trans(Bool, True{}, Nat.is_le(1n, D), False{}, sy(Bool, Nat.is_le(1n, D), True{}, hD), Equal.cong(Nat, Bool, w => Nat.is_le(1n, w), D, 0n, sy(Nat, 0n, D, hB))))
    case 1n+r:
      (r, hB)

def bot_i(fmin: Nat, +k0: Nat, +D: Nat, hf: {Nat.is_le(1n, fmin) == True{} : Bool}, hD: {Nat.is_le(1n, D) == True{} : Bool}, hB: {Nat.add(fmin, Nat.double(k0)) == 1n+D : Nat}) -> BT(Xd.edge_lo(fmin), D):
  match fmin:
    case 0n:
      ex_ft(BT(Xd.edge_lo(0n), D), hf)
    case 1n+p:
      match p:
        case 0n:
          bot_i1(k0, D, hD, succ_inj(Nat.double(k0), D, hB))
        case 1n+g:
          (k0, succ_inj(1n+Nat.add(g, Nat.double(k0)), D, hB))

def hd_ext(+x1: Nat, +y1: Nat, +l: Nat, +z: Nat, +D: Nat, hd: {Nat.add(x1, z) == Nat.add(D, y1) : Nat}) -> {Nat.add(Nat.add(x1, l), z) == Nat.add(D, Nat.add(y1, l)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(x1, l), z), Nat.add(x1, Nat.add(l, z)), Nat.add(D, Nat.add(y1, l)), add_assoc(x1, l, z),
    Equal.trans(Nat, Nat.add(x1, Nat.add(l, z)), Nat.add(x1, Nat.add(z, l)), Nat.add(D, Nat.add(y1, l)), Equal.cong(Nat, Nat, w => Nat.add(x1, w), Nat.add(l, z), Nat.add(z, l), add_comm(l, z)),
      Equal.trans(Nat, Nat.add(x1, Nat.add(z, l)), Nat.add(Nat.add(x1, z), l), Nat.add(D, Nat.add(y1, l)), sy(Nat, Nat.add(Nat.add(x1, z), l), Nat.add(x1, Nat.add(z, l)), add_assoc(x1, z, l)),
        Equal.trans(Nat, Nat.add(Nat.add(x1, z), l), Nat.add(Nat.add(D, y1), l), Nat.add(D, Nat.add(y1, l)), Equal.cong(Nat, Nat, w => Nat.add(w, l), Nat.add(x1, z), Nat.add(D, y1), hd), add_assoc(D, y1, l)))))

def fin3(+e: Bool, +L: List<&2, Nat>, +s: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +lo: Nat, +top: Nat, +D: Nat, +x1: Nat, +y1: Nat, +l: Nat, +i: Nat, +k: Nat, +eP: {Nat.add(D, Nat.double(i)) == top : Nat}, +hS: {Nat.is_le(Nat.add(bb, x1), kf_step(LOx(e, L, i, s), HIx(e, L, i, s))) == True{} : Bool}, +eB: {Nat.add(lo, Nat.double(k)) == D : Nat},
  +hd: {Nat.add(x1, z) == Nat.add(D, y1) : Nat}, +sm: {sf_match(l, ta, ha, tb, hb, x1, y1) == True{} : Bool}, +hx: {Nat.is_le(Nat.add(x1, l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(y1, l), m) == True{} : Bool}) ->
  DomR(Nat.add(x1, l), Nat.add(y1, l), fnew(Xd.span(lo, top), e, L, s, ta, ha, tb, hb, n, m, z, bb, top), top, lo, s, z, bb):
  +ed = {Equal.trans(Nat, Nat.sub(top, Nat.double(i)), Nat.sub(Nat.add(D, Nat.double(i)), Nat.double(i)), D, Equal.cong(Nat, Nat, w => Nat.sub(w, Nat.double(i)), top, Nat.add(D, Nat.double(i)), sy(Nat, Nat.add(D, Nat.double(i)), top, eP)), sub_r(D, Nat.double(i))) : {Nat.sub(top, Nat.double(i)) == D : Nat}}
  +ev = {new_at(e, L, Xd.span(lo, top), s, ta, ha, tb, hb, n, m, z, bb, top, i, lt_span(lo, k, i, top, D, eB, eP)) : {gn(fnew(Xd.span(lo, top), e, L, s, ta, ha, tb, hb, n, m, z, bb, top), i, s) == kf_value(LOx(e, L, i, s), HIx(e, L, i, s), ta, ha, tb, hb, n, m, z, bb, Nat.sub(top, Nat.double(i))) : Nat}}
  +v0 = {val_ge(LOx(e, L, i, s), HIx(e, L, i, s), ta, ha, tb, hb, n, m, z, bb, D, x1, y1, l, hS, hd, sm, hx, hy) : {Nat.is_le(Nat.add(bb, Nat.add(x1, l)), kf_value(LOx(e, L, i, s), HIx(e, L, i, s), ta, ha, tb, hb, n, m, z, bb, D)) == True{} : Bool}}
  +v1 = {cast_right(Nat.add(bb, Nat.add(x1, l)), kf_value(LOx(e, L, i, s), HIx(e, L, i, s), ta, ha, tb, hb, n, m, z, bb, Nat.sub(top, Nat.double(i))), kf_value(LOx(e, L, i, s), HIx(e, L, i, s), ta, ha, tb, hb, n, m, z, bb, D), Equal.cong(Nat, Nat, w => kf_value(LOx(e, L, i, s), HIx(e, L, i, s), ta, ha, tb, hb, n, m, z, bb, w), D, Nat.sub(top, Nat.double(i)), sy(Nat, Nat.sub(top, Nat.double(i)), D, ed)), v0) : {Nat.is_le(Nat.add(bb, Nat.add(x1, l)), kf_value(LOx(e, L, i, s), HIx(e, L, i, s), ta, ha, tb, hb, n, m, z, bb, Nat.sub(top, Nat.double(i)))) == True{} : Bool}}
  +v2 = {cast_right(Nat.add(bb, Nat.add(x1, l)), gn(fnew(Xd.span(lo, top), e, L, s, ta, ha, tb, hb, n, m, z, bb, top), i, s), kf_value(LOx(e, L, i, s), HIx(e, L, i, s), ta, ha, tb, hb, n, m, z, bb, Nat.sub(top, Nat.double(i))), sy(Nat, gn(fnew(Xd.span(lo, top), e, L, s, ta, ha, tb, hb, n, m, z, bb, top), i, s), kf_value(LOx(e, L, i, s), HIx(e, L, i, s), ta, ha, tb, hb, n, m, z, bb, Nat.sub(top, Nat.double(i))), ev), v1) : {Nat.is_le(Nat.add(bb, Nat.add(x1, l)), gn(fnew(Xd.span(lo, top), e, L, s, ta, ha, tb, hb, n, m, z, bb, top), i, s)) == True{} : Bool}}
  (D, (i, (k, (hd_ext(x1, y1, l, z, D, hd), (eP, (eB, v2))))))

def fin2(+e: Bool, +L: List<&2, Nat>, +s: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +lo: Nat, +top: Nat, +D: Nat, +x1: Nat, +y1: Nat, +l: Nat, tp: TP(e, L, s, bb, D, x1, top), bt: BT(lo, D),
  +hd: {Nat.add(x1, z) == Nat.add(D, y1) : Nat}, +sm: {sf_match(l, ta, ha, tb, hb, x1, y1) == True{} : Bool}, +hx: {Nat.is_le(Nat.add(x1, l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(y1, l), m) == True{} : Bool}) ->
  DomR(Nat.add(x1, l), Nat.add(y1, l), fnew(Xd.span(lo, top), e, L, s, ta, ha, tb, hb, n, m, z, bb, top), top, lo, s, z, bb):
  match tp:
    case (i, (eP, hS)):
      match bt:
        case (k, eB):
          fin3(e, L, s, ta, ha, tb, hb, n, m, z, bb, lo, top, D, x1, y1, l, i, k, eP, hS, eB, hd, sm, hx, hy)

# Forward dominance: the induction
# --------------------------------

def Stp(+L: List<&2, Nat>, +top: Nat, +fmin: Nat, +s: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat) -> List<&2, Nat>:
  fnew(Xd.span(Xd.edge_lo(fmin), Xd.edge_hi(top, Nat.add(n, z))), Nat.is_lt(top, Nat.add(n, z)), L, s, ta, ha, tb, hb, n, m, z, bb, Xd.edge_hi(top, Nat.add(n, z)))

def fhi(j: Nat, +n: Nat, +z: Nat) -> Nat:
  match j:
    case 0n:
      z
    case 1n+p:
      Xd.edge_hi(fhi(p, n, z), Nat.add(n, z))

def flo(j: Nat, +z: Nat) -> Nat:
  match j:
    case 0n:
      z
    case 1n+p:
      Xd.edge_lo(flo(p, z))

def fL(+j: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat) -> List<&2, Nat>:
  match j:
    case 0n:
      bb <> Nil{}
    case 1n+p:
      Stp(fL(p, ta, ha, tb, hb, n, m, z, bb), fhi(p, n, z), flo(p, z), Nat.sub(bb, 1n), ta, ha, tb, hb, n, m, z, bb)

def pred_le(+top: Nat) -> {Nat.is_le(Nat.sub(top, 1n), top) == True{} : Bool}:
  match top:
    case 0n:
      {==}
    case 1n+p:
      cast_le(Nat.sub(p, 0n), p, 1n+p, sy(Nat, Nat.sub(p, 0n), p, sub_zero(p)), le_step(p, p, le_refl(p)))

def eh_le(+e: Bool, +top: Nat, +d: Nat, +he: {Nat.is_lt(top, d) == e : Bool}, +h: {Nat.is_le(top, d) == True{} : Bool}) -> {Nat.is_le(Xd.edge_hi(top, d), d) == True{} : Bool}:
  match e:
    case True{}:
      cast_le(Xd.edge_hi(top, d), Nat.add(top, 1n), d, sy(Nat, Xd.edge_hi(top, d), Nat.add(top, 1n), eh_t(top, d, he)), cast_le(Nat.add(top, 1n), 1n+top, d, sy(Nat, Nat.add(top, 1n), 1n+top, add1(top)), le_of_lt(top, d, he)))
    case False{}:
      cast_le(Xd.edge_hi(top, d), Nat.sub(top, 1n), d, sy(Nat, Xd.edge_hi(top, d), Nat.sub(top, 1n), eh_f(top, d, he)), le_trans(Nat.sub(top, 1n), top, d, pred_le(top), h))

def fhi_le(+j: Nat, +n: Nat, +z: Nat) -> {Nat.is_le(fhi(j, n, z), Nat.add(n, z)) == True{} : Bool}:
  match j:
    case 0n:
      le_add_l(n, z)
    case 1n+p:
      eh_le(Nat.is_lt(fhi(p, n, z), Nat.add(n, z)), fhi(p, n, z), Nat.add(n, z), {==}, fhi_le(p, n, z))

def el_pos(f: Nat) -> {Nat.is_le(1n, Xd.edge_lo(f)) == True{} : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      match p:
        case 0n:
          {==}
        case 1n+g:
          le_zero(g)

def z_gt(+z: Nat, +m: Nat, hz: {z == Nat.add(m, 1n) : Nat}) -> {Nat.is_le(1n+m, z) == True{} : Bool}:
  cast_right(1n+m, z, Nat.add(m, 1n), sy(Nat, z, Nat.add(m, 1n), hz), cast_right(1n+m, Nat.add(m, 1n), 1n+m, sy(Nat, Nat.add(m, 1n), 1n+m, add1(m)), le_refl(1n+m)))

def flo_pos(+j: Nat, +z: Nat, +m: Nat, +hz: {z == Nat.add(m, 1n) : Nat}) -> {Nat.is_le(1n, flo(j, z)) == True{} : Bool}:
  match j:
    case 0n:
      le_trans(1n, 1n+m, z, le_zero(m), z_gt(z, m, hz))
    case 1n+p:
      el_pos(flo(p, z))

def pos_d(+x: Nat, +z: Nat, D: Nat, +y: Nat, +m: Nat, hz: {z == Nat.add(m, 1n) : Nat}, hd: {Nat.add(x, z) == Nat.add(D, y) : Nat}, hy: {Nat.is_le(y, m) == True{} : Bool}) -> {Nat.is_le(1n, D) == True{} : Bool}:
  match D:
    case 0n:
      no_grow({Nat.is_le(1n, 0n) == True{} : Bool}, m, le_trans(1n+m, y, m, cast_right(1n+m, y, Nat.add(x, z), hd, le_trans(1n+m, z, Nat.add(x, z), z_gt(z, m, hz), le_add_l(x, z))), hy))
    case 1n+r:
      le_zero(r)

def tl_drop(+A: List<&2, Nat>, +k: Nat) -> {um_tl(List.drop(&2, Nat, A, k)) == List.drop(&2, Nat, A, 1n+k) : List<&2, Nat>}:
  match A k:
    case Nil{} _:
      {==}
    case h <> t 0n:
      sy(List<&2, Nat>, List.drop(&2, Nat, t, 0n), t, drop0(t))
    case h <> t 1n+p:
      tl_drop(t, p)

def sub1_lt(+bb: Nat, hbb: {Nat.is_le(1n, bb) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(bb, 1n), bb) == True{} : Bool}:
  match bb:
    case 0n:
      ex_ft({Nat.is_lt(Nat.sub(0n, 1n), 0n) == True{} : Bool}, hbb)
    case 1n+p:
      lt_of_le(Nat.sub(p, 0n), 1n+p, cast_le(Nat.sub(p, 0n), p, p, sy(Nat, Nat.sub(p, 0n), p, sub_zero(p)), le_refl(p)))

def xs(b: Bool, +x: Nat) -> Nat:
  match b:
    case True{}:
      1n+x
    case False{}:
      x

def ys(b: Bool, +y: Nat) -> Nat:
  match b:
    case True{}:
      y
    case False{}:
      1n+y

def le_xs(b: Bool, +x: Nat) -> {Nat.is_le(x, xs(b, x)) == True{} : Bool}:
  match b:
    case True{}:
      le_step(x, x, le_refl(x))
    case False{}:
      le_refl(x)

def le_ys(b: Bool, +y: Nat) -> {Nat.is_le(y, ys(b, y)) == True{} : Bool}:
  match b:
    case True{}:
      le_refl(y)
    case False{}:
      le_step(y, y, le_refl(y))

def ex_app(+p1: List<&2, Step>, +p2: List<&2, Step>) -> {ex(List.append(&2, Step, p1, p2)) == Nat.add(ex(p1), ex(p2)) : Nat}:
  match p1:
    case Nil{}:
      {==}
    case SD{} <> t:
      Equal.cong(Nat, Nat, w => 1n+w, ex(List.append(&2, Step, t, p2)), Nat.add(ex(t), ex(p2)), ex_app(t, p2))
    case SI{} <> t:
      ex_app(t, p2)
    case SM{} <> t:
      Equal.cong(Nat, Nat, w => 1n+w, ex(List.append(&2, Step, t, p2)), Nat.add(ex(t), ex(p2)), ex_app(t, p2))

def ey_app(+p1: List<&2, Step>, +p2: List<&2, Step>) -> {ey(List.append(&2, Step, p1, p2)) == Nat.add(ey(p1), ey(p2)) : Nat}:
  match p1:
    case Nil{}:
      {==}
    case SD{} <> t:
      ey_app(t, p2)
    case SI{} <> t:
      Equal.cong(Nat, Nat, w => 1n+w, ey(List.append(&2, Step, t, p2)), Nat.add(ey(t), ey(p2)), ey_app(t, p2))
    case SM{} <> t:
      Equal.cong(Nat, Nat, w => 1n+w, ey(List.append(&2, Step, t, p2)), Nat.add(ey(t), ey(p2)), ey_app(t, p2))

def ex_reps(+l: Nat) -> {ex(reps(l, SM{}, Nil{})) == l : Nat}:
  match l:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, w => 1n+w, ex(reps(p, SM{}, Nil{})), p, ex_reps(p))

def ey_reps(+l: Nat) -> {ey(reps(l, SM{}, Nil{})) == l : Nat}:
  match l:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, w => 1n+w, ey(reps(p, SM{}, Nil{})), p, ey_reps(p))

def pc_reps(l: Nat) -> {pc(reps(l, SM{}, Nil{})) == 0n : Nat}:
  match l:
    case 0n:
      {==}
    case 1n+p:
      pc_reps(p)

def add_s_eq(+x: Nat, +e: Nat, +l: Nat, h: {e == l : Nat}) -> {Nat.add(x, 1n+e) == 1n+Nat.add(x, l) : Nat}:
  Equal.trans(Nat, Nat.add(x, 1n+e), 1n+Nat.add(x, e), 1n+Nat.add(x, l), add_succ(x, e), Equal.cong(Nat, Nat, w => 1n+Nat.add(x, w), e, l, h))

def ex_dec(+q0: List<&2, Step>, b: Bool, +l: Nat) -> {ex(List.append(&2, Step, q0, st(b) <> reps(l, SM{}, Nil{}))) == Nat.add(xs(b, ex(q0)), l) : Nat}:
  match b:
    case True{}:
      Equal.trans(Nat, ex(List.append(&2, Step, q0, SD{} <> reps(l, SM{}, Nil{}))), Nat.add(ex(q0), 1n+ex(reps(l, SM{}, Nil{}))), 1n+Nat.add(ex(q0), l), ex_app(q0, SD{} <> reps(l, SM{}, Nil{})), add_s_eq(ex(q0), ex(reps(l, SM{}, Nil{})), l, ex_reps(l)))
    case False{}:
      Equal.trans(Nat, ex(List.append(&2, Step, q0, SI{} <> reps(l, SM{}, Nil{}))), Nat.add(ex(q0), ex(reps(l, SM{}, Nil{}))), Nat.add(ex(q0), l), ex_app(q0, SI{} <> reps(l, SM{}, Nil{})), Equal.cong(Nat, Nat, w => Nat.add(ex(q0), w), ex(reps(l, SM{}, Nil{})), l, ex_reps(l)))

def ey_dec(+q0: List<&2, Step>, b: Bool, +l: Nat) -> {ey(List.append(&2, Step, q0, st(b) <> reps(l, SM{}, Nil{}))) == Nat.add(ys(b, ey(q0)), l) : Nat}:
  match b:
    case True{}:
      Equal.trans(Nat, ey(List.append(&2, Step, q0, SD{} <> reps(l, SM{}, Nil{}))), Nat.add(ey(q0), ey(reps(l, SM{}, Nil{}))), Nat.add(ey(q0), l), ey_app(q0, SD{} <> reps(l, SM{}, Nil{})), Equal.cong(Nat, Nat, w => Nat.add(ey(q0), w), ey(reps(l, SM{}, Nil{})), l, ey_reps(l)))
    case False{}:
      Equal.trans(Nat, ey(List.append(&2, Step, q0, SI{} <> reps(l, SM{}, Nil{}))), Nat.add(ey(q0), 1n+ey(reps(l, SM{}, Nil{}))), 1n+Nat.add(ey(q0), l), ey_app(q0, SI{} <> reps(l, SM{}, Nil{})), add_s_eq(ey(q0), ey(reps(l, SM{}, Nil{})), l, ey_reps(l)))

def pc_st(b: Bool, +l: Nat) -> {pc(st(b) <> reps(l, SM{}, Nil{})) == 1n : Nat}:
  match b:
    case True{}:
      Equal.cong(Nat, Nat, w => 1n+w, pc(reps(l, SM{}, Nil{})), 0n, pc_reps(l))
    case False{}:
      Equal.cong(Nat, Nat, w => 1n+w, pc(reps(l, SM{}, Nil{})), 0n, pc_reps(l))

def pc_dec(+q0: List<&2, Step>, +b: Bool, +l: Nat, +p: Nat, hc: {pc(List.append(&2, Step, q0, st(b) <> reps(l, SM{}, Nil{}))) == 1n+p : Nat}) -> {pc(q0) == p : Nat}:
  +R = {st(b) <> reps(l, SM{}, Nil{}) : List<&2, Step>}
  succ_inj(pc(q0), p, Equal.trans(Nat, 1n+pc(q0), Nat.add(pc(q0), 1n), 1n+p, sy(Nat, Nat.add(pc(q0), 1n), 1n+pc(q0), add1(pc(q0))),
    Equal.trans(Nat, Nat.add(pc(q0), 1n), Nat.add(pc(q0), pc(R)), 1n+p, Equal.cong(Nat, Nat, w => Nat.add(pc(q0), w), 1n, pc(R), sy(Nat, pc(R), 1n, pc_st(b, l))),
      Equal.trans(Nat, Nat.add(pc(q0), pc(R)), pc(List.append(&2, Step, q0, R)), 1n+p, sy(Nat, pc(List.append(&2, Step, q0, R)), Nat.add(pc(q0), pc(R)), pc_app(q0, R)), hc))))

# Forward dominance: assembly
# ---------------------------

def dom_sd(+L: List<&2, Nat>, +top: Nat, +fmin: Nat, +s: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +hz: {z == Nat.add(m, 1n) : Nat}, +hs: {Nat.is_lt(s, bb) == True{} : Bool}, +htop: {Nat.is_le(top, Nat.add(n, z)) == True{} : Bool}, +hfm: {Nat.is_le(1n, fmin) == True{} : Bool}, +l: Nat, +x0: Nat, +y0: Nat, +D0: Nat, +i0: Nat, +k0: Nat, +hd0: {Nat.add(x0, z) == Nat.add(D0, y0) : Nat}, +hP0: {Nat.add(D0, Nat.double(i0)) == top : Nat}, +hB0: {Nat.add(fmin, Nat.double(k0)) == D0 : Nat},
  +V: {Nat.is_le(Nat.add(bb, x0), gn(L, i0, s)) == True{} : Bool}, +hv: {ppv(reps(l, SM{}, Nil{}), List.drop(&2, Nat, A, 1n+x0), List.drop(&2, Nat, B, y0)) == True{} : Bool}, +hx: {Nat.is_le(Nat.add(1n+x0, l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(y0, l), m) == True{} : Bool}) ->
  DomR(Nat.add(1n+x0, l), Nat.add(y0, l), Stp(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb), Xd.edge_hi(top, Nat.add(n, z)), Xd.edge_lo(fmin), s, z, bb):
  fin2(Nat.is_lt(top, Nat.add(n, z)), L, s, ta, ha, tb, hb, n, m, z, bb, Xd.edge_lo(fmin), Xd.edge_hi(top, Nat.add(n, z)), 1n+D0, 1n+x0, y0, l,
    top_d(Nat.is_lt(top, Nat.add(n, z)), L, i0, top, n, z, D0, x0, y0, bb, s, {==}, htop, hP0, hd0, le_trans(1n+x0, Nat.add(1n+x0, l), n, le_add_r(1n+x0, l), hx), hs, V),
    bot_d(fmin, k0, D0, hfm, hB0),
    Equal.cong(Nat, Nat, w => 1n+w, Nat.add(x0, z), Nat.add(D0, y0), hd0),
    sfm_ppv(l, ta, ha, tb, hb, A, B, n, m, P, Q, wa, wb, 1n+x0, y0, hx, hy, hv), hx, hy)

def dom_si(+L: List<&2, Nat>, +top: Nat, +fmin: Nat, +s: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +hz: {z == Nat.add(m, 1n) : Nat}, +hs: {Nat.is_lt(s, bb) == True{} : Bool}, +htop: {Nat.is_le(top, Nat.add(n, z)) == True{} : Bool}, +hfm: {Nat.is_le(1n, fmin) == True{} : Bool}, +l: Nat, +x0: Nat, +y0: Nat, +D: Nat, +i0: Nat, +k0: Nat, +hd0: {Nat.add(x0, z) == Nat.add(1n+D, y0) : Nat}, +hP0: {Nat.add(1n+D, Nat.double(i0)) == top : Nat}, +hB0: {Nat.add(fmin, Nat.double(k0)) == 1n+D : Nat},
  +V: {Nat.is_le(Nat.add(bb, x0), gn(L, i0, s)) == True{} : Bool}, +hv: {ppv(reps(l, SM{}, Nil{}), List.drop(&2, Nat, A, x0), List.drop(&2, Nat, B, 1n+y0)) == True{} : Bool}, +hx: {Nat.is_le(Nat.add(x0, l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(1n+y0, l), m) == True{} : Bool}) ->
  DomR(Nat.add(x0, l), Nat.add(1n+y0, l), Stp(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb), Xd.edge_hi(top, Nat.add(n, z)), Xd.edge_lo(fmin), s, z, bb):
  +hd1 = {Equal.trans(Nat, Nat.add(x0, z), 1n+Nat.add(D, y0), Nat.add(D, 1n+y0), hd0, sy(Nat, Nat.add(D, 1n+y0), 1n+Nat.add(D, y0), add_succ(D, y0))) : {Nat.add(x0, z) == Nat.add(D, 1n+y0) : Nat}}
  +hD = {pos_d(x0, z, D, 1n+y0, m, hz, hd1, le_trans(1n+y0, Nat.add(1n+y0, l), m, le_add_r(1n+y0, l), hy)) : {Nat.is_le(1n, D) == True{} : Bool}}
  fin2(Nat.is_lt(top, Nat.add(n, z)), L, s, ta, ha, tb, hb, n, m, z, bb, Xd.edge_lo(fmin), Xd.edge_hi(top, Nat.add(n, z)), D, x0, 1n+y0, l,
    top_i(Nat.is_lt(top, Nat.add(n, z)), L, i0, top, n, z, D, x0, bb, s, {==}, hP0, hs, V),
    bot_i(fmin, k0, D, hfm, hD, hB0),
    hd1,
    sfm_ppv(l, ta, ha, tb, hb, A, B, n, m, P, Q, wa, wb, x0, 1n+y0, hx, hy, hv), hx, hy)

def dom_fi(+L: List<&2, Nat>, +top: Nat, +fmin: Nat, +s: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +hz: {z == Nat.add(m, 1n) : Nat}, +hs: {Nat.is_lt(s, bb) == True{} : Bool}, +htop: {Nat.is_le(top, Nat.add(n, z)) == True{} : Bool}, +hfm: {Nat.is_le(1n, fmin) == True{} : Bool}, +l: Nat, +x0: Nat, +y0: Nat, +D0: Nat, +i0: Nat, +k0: Nat, +hd0: {Nat.add(x0, z) == Nat.add(D0, y0) : Nat}, +hP0: {Nat.add(D0, Nat.double(i0)) == top : Nat}, +hB0: {Nat.add(fmin, Nat.double(k0)) == D0 : Nat},
  +V: {Nat.is_le(Nat.add(bb, x0), gn(L, i0, s)) == True{} : Bool}, +hv: {ppv(reps(l, SM{}, Nil{}), List.drop(&2, Nat, A, x0), List.drop(&2, Nat, B, 1n+y0)) == True{} : Bool}, +hx: {Nat.is_le(Nat.add(x0, l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(1n+y0, l), m) == True{} : Bool}) ->
  DomR(Nat.add(x0, l), Nat.add(1n+y0, l), Stp(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb), Xd.edge_hi(top, Nat.add(n, z)), Xd.edge_lo(fmin), s, z, bb):
  match D0:
    case 0n:
      ex_ft(DomR(Nat.add(x0, l), Nat.add(1n+y0, l), Stp(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb), Xd.edge_hi(top, Nat.add(n, z)), Xd.edge_lo(fmin), s, z, bb), pos_d(x0, z, 0n, y0, m, hz, hd0, le_trans(y0, 1n+y0, m, le_step(y0, y0, le_refl(y0)), le_trans(1n+y0, Nat.add(1n+y0, l), m, le_add_r(1n+y0, l), hy))))
    case 1n+D:
      dom_si(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb, A, B, P, Q, wa, wb, hz, hs, htop, hfm, l, x0, y0, D, i0, k0, hd0, hP0, hB0, V, hv, hx, hy)

def dom_f(b: Bool, +L: List<&2, Nat>, +top: Nat, +fmin: Nat, +s: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +hz: {z == Nat.add(m, 1n) : Nat}, +hs: {Nat.is_lt(s, bb) == True{} : Bool}, +htop: {Nat.is_le(top, Nat.add(n, z)) == True{} : Bool}, +hfm: {Nat.is_le(1n, fmin) == True{} : Bool}, +l: Nat, +x0: Nat, +y0: Nat, +D0: Nat, +i0: Nat, +k0: Nat, +hd0: {Nat.add(x0, z) == Nat.add(D0, y0) : Nat}, +hP0: {Nat.add(D0, Nat.double(i0)) == top : Nat}, +hB0: {Nat.add(fmin, Nat.double(k0)) == D0 : Nat},
  +V: {Nat.is_le(Nat.add(bb, x0), gn(L, i0, s)) == True{} : Bool}, +hv: {ppv(st(b) <> reps(l, SM{}, Nil{}), List.drop(&2, Nat, A, x0), List.drop(&2, Nat, B, y0)) == True{} : Bool}, +hx: {Nat.is_le(Nat.add(xs(b, x0), l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(ys(b, y0), l), m) == True{} : Bool}) ->
  DomR(Nat.add(xs(b, x0), l), Nat.add(ys(b, y0), l), Stp(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb), Xd.edge_hi(top, Nat.add(n, z)), Xd.edge_lo(fmin), s, z, bb):
  match b:
    case True{}:
      dom_sd(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb, A, B, P, Q, wa, wb, hz, hs, htop, hfm, l, x0, y0, D0, i0, k0, hd0, hP0, hB0, V,
        Equal.trans(Bool, ppv(reps(l, SM{}, Nil{}), List.drop(&2, Nat, A, 1n+x0), List.drop(&2, Nat, B, y0)), ppv(reps(l, SM{}, Nil{}), um_tl(List.drop(&2, Nat, A, x0)), List.drop(&2, Nat, B, y0)), True{},
          Equal.cong(List<&2, Nat>, Bool, w => ppv(reps(l, SM{}, Nil{}), w, List.drop(&2, Nat, B, y0)), List.drop(&2, Nat, A, 1n+x0), um_tl(List.drop(&2, Nat, A, x0)), sy(List<&2, Nat>, um_tl(List.drop(&2, Nat, A, x0)), List.drop(&2, Nat, A, 1n+x0), tl_drop(A, x0))), hv), hx, hy)
    case False{}:
      dom_fi(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb, A, B, P, Q, wa, wb, hz, hs, htop, hfm, l, x0, y0, D0, i0, k0, hd0, hP0, hB0, V,
        Equal.trans(Bool, ppv(reps(l, SM{}, Nil{}), List.drop(&2, Nat, A, x0), List.drop(&2, Nat, B, 1n+y0)), ppv(reps(l, SM{}, Nil{}), List.drop(&2, Nat, A, x0), um_tl(List.drop(&2, Nat, B, y0))), True{},
          Equal.cong(List<&2, Nat>, Bool, w => ppv(reps(l, SM{}, Nil{}), List.drop(&2, Nat, A, x0), w), List.drop(&2, Nat, B, 1n+y0), um_tl(List.drop(&2, Nat, B, y0)), sy(List<&2, Nat>, um_tl(List.drop(&2, Nat, B, y0)), List.drop(&2, Nat, B, 1n+y0), tl_drop(B, y0))), hv), hx, hy)

def dom_e(b: Bool, +L: List<&2, Nat>, +top: Nat, +fmin: Nat, +s: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +hz: {z == Nat.add(m, 1n) : Nat}, +hs: {Nat.is_lt(s, bb) == True{} : Bool}, +htop: {Nat.is_le(top, Nat.add(n, z)) == True{} : Bool}, +hfm: {Nat.is_le(1n, fmin) == True{} : Bool}, +l: Nat, +x0: Nat, +y0: Nat, +hv: {ppv(st(b) <> reps(l, SM{}, Nil{}), List.drop(&2, Nat, A, x0), List.drop(&2, Nat, B, y0)) == True{} : Bool},
  +hx: {Nat.is_le(Nat.add(xs(b, x0), l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(ys(b, y0), l), m) == True{} : Bool}, r: DomR(x0, y0, L, top, fmin, s, z, bb)) ->
  DomR(Nat.add(xs(b, x0), l), Nat.add(ys(b, y0), l), Stp(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb), Xd.edge_hi(top, Nat.add(n, z)), Xd.edge_lo(fmin), s, z, bb):
  match r:
    case (D0, (i0, (k0, (hd0, (hP0, (hB0, V)))))):
      dom_f(b, L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb, A, B, P, Q, wa, wb, hz, hs, htop, hfm, l, x0, y0, D0, i0, k0, hd0, hP0, hB0, V, hv, hx, hy)

def Dom(+j: Nat, +L: List<&2, Nat>, +top: Nat, +fmin: Nat, +s: Nat, +z: Nat, +bb: Nat, +n: Nat, +m: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>) -> Type:
  @q:List<&2, Step> -> {ppv(q, A, B) == True{} : Bool} -> {pc(q) == j : Nat} -> {Nat.is_le(ex(q), n) == True{} : Bool} -> {Nat.is_le(ey(q), m) == True{} : Bool} -> DomR(ex(q), ey(q), L, top, fmin, s, z, bb)

def dom_d(+q0: List<&2, Step>, b: Bool, +L: List<&2, Nat>, +top: Nat, +fmin: Nat, +s: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +hz: {z == Nat.add(m, 1n) : Nat}, +hs: {Nat.is_lt(s, bb) == True{} : Bool}, +htop: {Nat.is_le(top, Nat.add(n, z)) == True{} : Bool}, +hfm: {Nat.is_le(1n, fmin) == True{} : Bool}, +p: Nat, +l: Nat, ih: Dom(p, L, top, fmin, s, z, bb, n, m, A, B),
  pr: {ppv(q0, A, B) == True{} : Bool} & {ppv(st(b) <> reps(l, SM{}, Nil{}), List.drop(&2, Nat, A, ex(q0)), List.drop(&2, Nat, B, ey(q0))) == True{} : Bool},
  hc0: {pc(q0) == p : Nat}, hx0: {Nat.is_le(ex(q0), n) == True{} : Bool}, hy0: {Nat.is_le(ey(q0), m) == True{} : Bool},
  +hx: {Nat.is_le(Nat.add(xs(b, ex(q0)), l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(ys(b, ey(q0)), l), m) == True{} : Bool}) ->
  DomR(Nat.add(xs(b, ex(q0)), l), Nat.add(ys(b, ey(q0)), l), Stp(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb), Xd.edge_hi(top, Nat.add(n, z)), Xd.edge_lo(fmin), s, z, bb):
  match pr:
    case (hv0, hv1):
      dom_e(b, L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb, A, B, P, Q, wa, wb, hz, hs, htop, hfm, l, ex(q0), ey(q0), hv1, hx, hy, ih(q0, hv0, hc0, hx0, hy0))

def dom_c(+q0: List<&2, Step>, +b: Bool, +l: Nat, +L: List<&2, Nat>, +top: Nat, +fmin: Nat, +s: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +hz: {z == Nat.add(m, 1n) : Nat}, +hs: {Nat.is_lt(s, bb) == True{} : Bool}, +htop: {Nat.is_le(top, Nat.add(n, z)) == True{} : Bool}, +hfm: {Nat.is_le(1n, fmin) == True{} : Bool}, +p: Nat, ih: Dom(p, L, top, fmin, s, z, bb, n, m, A, B),
  +hv: {ppv(List.append(&2, Step, q0, st(b) <> reps(l, SM{}, Nil{})), A, B) == True{} : Bool}, +hc: {pc(List.append(&2, Step, q0, st(b) <> reps(l, SM{}, Nil{}))) == 1n+p : Nat},
  +hx: {Nat.is_le(Nat.add(xs(b, ex(q0)), l), n) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(ys(b, ey(q0)), l), m) == True{} : Bool}) ->
  DomR(Nat.add(xs(b, ex(q0)), l), Nat.add(ys(b, ey(q0)), l), Stp(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb), Xd.edge_hi(top, Nat.add(n, z)), Xd.edge_lo(fmin), s, z, bb):
  dom_d(q0, b, L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb, A, B, P, Q, wa, wb, hz, hs, htop, hfm, p, l, ih, ppv_split(q0, st(b) <> reps(l, SM{}, Nil{}), A, B, hv), pc_dec(q0, b, l, p, hc),
    le_trans(ex(q0), xs(b, ex(q0)), n, le_xs(b, ex(q0)), le_trans(xs(b, ex(q0)), Nat.add(xs(b, ex(q0)), l), n, le_add_r(xs(b, ex(q0)), l), hx)),
    le_trans(ey(q0), ys(b, ey(q0)), m, le_ys(b, ey(q0)), le_trans(ys(b, ey(q0)), Nat.add(ys(b, ey(q0)), l), m, le_add_r(ys(b, ey(q0)), l), hy)),
    hx, hy)

def dom_s2(+q: List<&2, Step>, +q0: List<&2, Step>, +b: Bool, +l: Nat, +eq: {q == List.append(&2, Step, q0, st(b) <> reps(l, SM{}, Nil{})) : List<&2, Step>}, +L: List<&2, Nat>, +top: Nat, +fmin: Nat, +s: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +hz: {z == Nat.add(m, 1n) : Nat}, +hs: {Nat.is_lt(s, bb) == True{} : Bool}, +htop: {Nat.is_le(top, Nat.add(n, z)) == True{} : Bool}, +hfm: {Nat.is_le(1n, fmin) == True{} : Bool}, +p: Nat, ih: Dom(p, L, top, fmin, s, z, bb, n, m, A, B),
  +hv: {ppv(q, A, B) == True{} : Bool}, +hc: {pc(q) == 1n+p : Nat}, +hx: {Nat.is_le(ex(q), n) == True{} : Bool}, +hy: {Nat.is_le(ey(q), m) == True{} : Bool}) ->
  DomR(ex(q), ey(q), Stp(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb), Xd.edge_hi(top, Nat.add(n, z)), Xd.edge_lo(fmin), s, z, bb):
  +AP = {List.append(&2, Step, q0, st(b) <> reps(l, SM{}, Nil{})) : List<&2, Step>}
  +eqx = {Equal.trans(Nat, ex(q), ex(AP), Nat.add(xs(b, ex(q0)), l), Equal.cong(List<&2, Step>, Nat, w => ex(w), q, AP, eq), ex_dec(q0, b, l)) : {ex(q) == Nat.add(xs(b, ex(q0)), l) : Nat}}
  +eqy = {Equal.trans(Nat, ey(q), ey(AP), Nat.add(ys(b, ey(q0)), l), Equal.cong(List<&2, Step>, Nat, w => ey(w), q, AP, eq), ey_dec(q0, b, l)) : {ey(q) == Nat.add(ys(b, ey(q0)), l) : Nat}}
  +eqr = {sy(List<&2, Step>, q, AP, eq) : {AP == q : List<&2, Step>}}
  %sy(Nat, ex(q), Nat.add(xs(b, ex(q0)), l), eqx) : DomR(_, ey(q), Stp(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb), Xd.edge_hi(top, Nat.add(n, z)), Xd.edge_lo(fmin), s, z, bb)
  %sy(Nat, ey(q), Nat.add(ys(b, ey(q0)), l), eqy) : DomR(Nat.add(xs(b, ex(q0)), l), _, Stp(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb), Xd.edge_hi(top, Nat.add(n, z)), Xd.edge_lo(fmin), s, z, bb)
  dom_c(q0, b, l, L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb, A, B, P, Q, wa, wb, hz, hs, htop, hfm, p, ih,
    Equal.trans(Bool, ppv(AP, A, B), ppv(q, A, B), True{}, Equal.cong(List<&2, Step>, Bool, w => ppv(w, A, B), AP, q, eqr), hv),
    Equal.trans(Nat, pc(AP), pc(q), 1n+p, Equal.cong(List<&2, Step>, Nat, w => pc(w), AP, q, eqr), hc),
    cast_le(Nat.add(xs(b, ex(q0)), l), ex(q), n, eqx, hx),
    cast_le(Nat.add(ys(b, ey(q0)), l), ey(q), m, eqy, hy))

def dom_s(+q: List<&2, Step>, +L: List<&2, Nat>, +top: Nat, +fmin: Nat, +s: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +hz: {z == Nat.add(m, 1n) : Nat}, +hs: {Nat.is_lt(s, bb) == True{} : Bool}, +htop: {Nat.is_le(top, Nat.add(n, z)) == True{} : Bool}, +hfm: {Nat.is_le(1n, fmin) == True{} : Bool}, +p: Nat, ih: Dom(p, L, top, fmin, s, z, bb, n, m, A, B), pd: PDec(q),
  +hv: {ppv(q, A, B) == True{} : Bool}, +hc: {pc(q) == 1n+p : Nat}, +hx: {Nat.is_le(ex(q), n) == True{} : Bool}, +hy: {Nat.is_le(ey(q), m) == True{} : Bool}) ->
  DomR(ex(q), ey(q), Stp(L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb), Xd.edge_hi(top, Nat.add(n, z)), Xd.edge_lo(fmin), s, z, bb):
  match pd:
    case (q0, (b, (l, eq))):
      dom_s2(q, q0, b, l, eq, L, top, fmin, s, ta, ha, tb, hb, n, m, z, bb, A, B, P, Q, wa, wb, hz, hs, htop, hfm, p, ih, hv, hc, hx, hy)

def dom_base(+q: List<&2, Step>, +A: List<&2, Nat>, +B: List<&2, Nat>, +z: Nat, +bb: Nat, +s: Nat, +hh: {Xd.heads_eq(A, B) == False{} : Bool}, hv: {ppv(q, A, B) == True{} : Bool}, hc: {pc(q) == 0n : Nat}) ->
  DomR(ex(q), ey(q), bb <> Nil{}, z, z, s, z, bb):
  match q:
    case Nil{}:
      (z, (0n, (0n, (sy(Nat, Nat.add(z, 0n), z, add_zero(z)), (add_zero(z), (add_zero(z), cast_le(Nat.add(bb, 0n), bb, bb, sy(Nat, Nat.add(bb, 0n), bb, add_zero(bb)), le_refl(bb))))))))
    case SD{} <> t:
      absurd(DomR(ex(SD{} <> t), ey(SD{} <> t), bb <> Nil{}, z, z, s, z, bb), nz_empty(pc(t), hc))
    case SI{} <> t:
      absurd(DomR(ex(SI{} <> t), ey(SI{} <> t), bb <> Nil{}, z, z, s, z, bb), nz_empty(pc(t), hc))
    case SM{} <> t:
      tf_of(DomR(ex(SM{} <> t), ey(SM{} <> t), bb <> Nil{}, z, z, s, z, bb), Xd.heads_eq(A, B), and_l(Xd.heads_eq(A, B), ppv(t, um_tl(A), um_tl(B)), hv), hh)

# Every prefix path of exact cost j ends on a diagonal of iteration j,
# at or before the furthest point that iteration stores there.
def dom(+j: Nat, +ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, -P: List<&2, Nat>, -Q: List<&2, Nat>, +wa: W(ta, ha, A, n, P), +wb: W(tb, hb, B, m, Q), +hz: {z == Nat.add(m, 1n) : Nat}, +hbb: {Nat.is_le(1n, bb) == True{} : Bool}, +hh: {Xd.heads_eq(A, B) == False{} : Bool},
  +q: List<&2, Step>, +hv: {ppv(q, A, B) == True{} : Bool}, +hc: {pc(q) == j : Nat}, +hx: {Nat.is_le(ex(q), n) == True{} : Bool}, +hy: {Nat.is_le(ey(q), m) == True{} : Bool}) ->
  DomR(ex(q), ey(q), fL(j, ta, ha, tb, hb, n, m, z, bb), fhi(j, n, z), flo(j, z), Nat.sub(bb, 1n), z, bb):
  match j:
    case 0n:
      dom_base(q, A, B, z, bb, Nat.sub(bb, 1n), hh, hv, hc)
    case 1n+p:
      dom_s(q, fL(p, ta, ha, tb, hb, n, m, z, bb), fhi(p, n, z), flo(p, z), Nat.sub(bb, 1n), ta, ha, tb, hb, n, m, z, bb, A, B, P, Q, wa, wb, hz, sub1_lt(bb, hbb), fhi_le(p, n, z), flo_pos(p, z, m, hz), p,
        (q0 => h0 => h1 => h2 => h3 => dom(p, ta, ha, tb, hb, n, m, z, bb, A, B, P, Q, wa, wb, hz, hbb, hh, q0, h0, h1, h2, h3)), pdec(q, p, hc), hv, hc, hx, hy)
