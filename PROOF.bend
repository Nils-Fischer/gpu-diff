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
