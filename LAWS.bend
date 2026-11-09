# xdiff: the laws. The human states them; PROOF.bend must prove them.
# Lines are the same when their ids are the same.

import Base
import ./main.bend as Xd
import ./SPEC.bend as Spec

# The script is correct
# ---------------------

# LAW: for all flags, applying the script to a gives b
law replays:
  for +f: Xd.Flags
  for +a: List<&2, Xd.Rec>
  for +b: List<&2, Xd.Rec>
  {Spec.apply(Xd.diff(f, a, b), 0n, Spec.ids(a), 0n, Spec.ids(b)) == Spec.ids(b) : List<&2, Nat>}

# LAW: for all flags, the script is ordered, inside both files, aligned,
# has no empty hunk, and has one or more unchanged lines between hunks
law well_formed:
  for +f: Xd.Flags
  for +a: List<&2, Xd.Rec>
  for +b: List<&2, Xd.Rec>
  {Spec.wf(Xd.diff(f, a, b), True{}, 0n, 0n, List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == True{} : Bool}

# DERIVED: same_is_empty follows from block_added with an empty block
# and well_formed, which requires every hunk to have positive cost.

# The script is small
# -------------------

# LAW: for all flags, adding one block inside shared context costs the
# length of the block. Fast mode needs this: it is not globally minimal.
law block_added:
  for +f: Xd.Flags
  for +p: List<&2, Xd.Rec>
  for +q: List<&2, Xd.Rec>
  for +r: List<&2, Xd.Rec>
  {Spec.cost(Xd.diff(f, List.append(&2, Xd.Rec, p, q), List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)))) == List.length(&2, Xd.Rec, r) : Nat}

# LAW: for all flags, removing one block inside shared context costs the
# length of the block
law block_removed:
  for +f: Xd.Flags
  for +p: List<&2, Xd.Rec>
  for +q: List<&2, Xd.Rec>
  for +r: List<&2, Xd.Rec>
  {Spec.cost(Xd.diff(f, List.append(&2, Xd.Rec, p, List.append(&2, Xd.Rec, r, q)), List.append(&2, Xd.Rec, p, q))) == List.length(&2, Xd.Rec, r) : Nat}

# LAW: the indent heuristic moves hunks and never changes their cost
law indent_keeps_cost:
  for +m: Bool
  for +a: List<&2, Xd.Rec>
  for +b: List<&2, Xd.Rec>
  {Spec.cost(Xd.diff(Xd.Flags{m, True{}}, a, b)) == Spec.cost(Xd.diff(Xd.Flags{m, False{}}, a, b)) : Nat}

# LAW: in minimal mode, no valid script changes fewer lines
law minimal:
  for +ind: Bool
  for +a: List<&2, Xd.Rec>
  for +b: List<&2, Xd.Rec>
  for s: List<&2, Xd.Hunk>
  for v: Spec.Valid(s, a, b)
  {Nat.is_le(Spec.cost(Xd.diff(Xd.Flags{True{}, ind}, a, b)), Spec.cost(s)) == True{} : Bool}

# Phases (xdl_recs_cmp, xdl_change_compact, xdl_build_script)
# -----------------------------------------------------------

# LAW: compare never runs out of fuel. Rejects fuel spent per call
# instead of per depth.
law compare_fuel_enough:
  for +m: Bool
  for +a: List<&2, Xd.Rec>
  for +b: List<&2, Xd.Rec>
  {Spec.ran_out(Xd.compare(m, a, b)) == False{} : Bool}

# LAW: compare gives one flag per line, and the unchanged lines of both
# files are the same. Rejects marking every line unchanged.
law compare_aligned:
  for +m: Bool
  for +a: List<&2, Xd.Rec>
  for +b: List<&2, Xd.Rec>
  {Spec.marks_ok(Spec.marks_of(Xd.compare(m, a, b)), a, b) == True{} : Bool}

# LAW: for any aligned flags, one compaction pass keeps them aligned and
# keeps the count of changed lines. Rejects clearing all flags, and a
# slide across lines that differ.
law compact_preserves:
  for +ind: Bool
  for +a: List<&2, Xd.Rec>
  for +b: List<&2, Xd.Rec>
  for +ma: List<&2, Bool>
  for +mb: List<&2, Bool>
  for valid: {Spec.marks_ok(Xd.Marks{ma, mb}, a, b) == True{} : Bool}
  {Spec.marks_ok(Xd.Marks{Xd.compact(ind, a, b, ma, mb), mb}, a, b) == True{} : Bool}
    & {Spec.changed(Xd.compact(ind, a, b, ma, mb)) == Spec.changed(ma) : Nat}

# LAW: for any aligned flags, the script is valid and marks exactly
# those flags. Rejects a script that ignores the flags, and two adjacent
# hunks where one run crosses a parallel join.
law build_faithful:
  for +a: List<&2, Xd.Rec>
  for +b: List<&2, Xd.Rec>
  for +marks: Xd.Marks
  for valid: {Spec.marks_ok(marks, a, b) == True{} : Bool}
  Spec.Valid(Xd.build_script(marks), a, b)
    & {Spec.script_marks(Xd.build_script(marks), List.length(&2, Xd.Rec, a), List.length(&2, Xd.Rec, b)) == marks : Xd.Marks}

# get_indent
# ----------

# LAW: n spaces and then a non-space byte give column n, clamped at 200
law indent_spaces:
  for +n: Nat
  for +h: U32
  for e: {Spec.is_space(h) == False{} : Bool}
  for +t: List<&2, U32>
  {Xd.get_indent(List.append(&2, U32, Spec.spaces(n), h <> t)) == Xd.Col{Nat.min(n, 200n)} : Xd.Indent}

# LAW: a line of only n spaces is blank below 200, and column 200 above
law indent_blank:
  for +n: Nat
  {Xd.get_indent(Spec.spaces(n)) == Spec.blank_or_cap(Nat.is_lt(n, 200n)) : Xd.Indent}

# LAW: before any rest of line, a tab acts as spaces to the next multiple of 8
law indent_tab:
  for +k: Nat
  for +t: List<&2, U32>
  {Xd.get_indent(List.append(&2, U32, Spec.spaces(k), 9 <> t)) == Xd.get_indent(List.append(&2, U32, Spec.spaces(Spec.tab_stop(k)), t)) : Xd.Indent}

# LAW: line feed and carriage return add no column
law indent_line_end:
  for +k: Nat
  for +c: U32
  for e: {Spec.is_line_end(c) == True{} : Bool}
  for +t: List<&2, U32>
  {Xd.get_indent(List.append(&2, U32, Spec.spaces(k), c <> t)) == Xd.get_indent(List.append(&2, U32, Spec.spaces(k), t)) : Xd.Indent}
