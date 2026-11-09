import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
# Usage: mutate.py <corpus_dir> <work_dir> [name_regex] [jobs]
P = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
FZ = sys.argv[1]
W = sys.argv[2]
FILTER = re.compile(sys.argv[3]) if len(sys.argv) > 3 else None
JOBS = int(sys.argv[4]) if len(sys.argv) > 4 else 1
src = open(f"{P}/main.bend").read()
env = dict(os.environ, PATH=os.path.expanduser("~/.bend/bin:") + os.environ["PATH"], BEND_NO_TELEMETRY="1")
MUT = [
 ("snake limit 20->21", "Nat.is_gt(k, 20n)", "Nat.is_gt(k, 21n)"),
 ("K_HEUR 4->5", "Nat.mul(4n, ec)", "Nat.mul(5n, ec)"),
 ("heur_min 256->257", "Nat.is_gt(ec, 256n)", "Nat.is_gt(ec, 257n)"),
 ("snake_down len", "snake_down(19n,", "snake_down(18n,"),
 ("snake_up len", "snake_up(19n,", "snake_up(18n,"),
 ("fheur guard", "Nat.is_le(20n, i1)", "Nat.is_le(21n, i1)"),
 ("bheur guard", "Nat.is_le(Nat.add(i1, 20n), n)", "Nat.is_le(Nat.add(i1, 21n), n)"),
 ("fcut real tie", "Nat.is_le(fb, s)", "Nat.is_le(fb, Nat.add(s, 1n))"),
 ("cutoff ge->gt", "Nat.is_ge(ec, mx)", "Nat.is_gt(ec, mx)"),
 ("fcut tie", "Nat.is_le(fb, s)", "Nat.is_lt(fb, s)"),
 ("bcut tie", "Nat.is_lt(s, fb)", "Nat.is_le(s, fb)"),
 ("cut side tie", "Nat.is_lt(Nat.sub(Nat.add(n, m), bb)", "Nat.is_le(Nat.sub(Nat.add(n, m), bb)"),
 ("fwd pick tie", "nat_pick(Nat.is_ge(lo, hi), Nat.add(lo, 1n), hi)", "nat_pick(Nat.is_gt(lo, hi), Nat.add(lo, 1n), hi)"),
 ("bwd pick tie", "nat_pick(Nat.is_lt(lo, hi), lo, Nat.sub(hi, 1n))", "nat_pick(Nat.is_le(lo, hi), lo, Nat.sub(hi, 1n))"),
 ("blank weight", "Nat.mul(30n, total)", "Nat.mul(29n, total)"),
 ("outdent 24", "Sc{0n, 24n, 0n}", "Sc{0n, 25n, 0n}"),
 ("dedent 23", "Sc{0n, 23n, 0n}", "Sc{0n, 22n, 0n}"),
 ("with-blank 17", "Sc{0n, 17n, 0n}", "Sc{0n, 18n, 0n}"),
 ("indent weight", "Nat.add(lhs, 60n)", "Nat.add(lhs, 61n)"),
 ("slide limit 100", "Nat.sub(e, 100n)", "Nat.sub(e, 101n)"),
 ("score tie", "Nat.is_le(lhs, rhs)", "Nat.is_lt(lhs, rhs)"),
 ("align to other", "su(e, ta, ha, tg, hg, 0n, True{}, s, e, k, em, ee, prev, next, more_up(ta, ha, tg, hg, 0n, True{}, s, e, k))", "su(e, ta, ha, tg, hg, 0n, False{}, s, e, k, em, ee, prev, next, more_up(ta, ha, tg, hg, 0n, False{}, s, e, k))"),
 ("blank scan cap", "Nat.is_eq(b1, 20n)", "Nat.is_eq(b1, 19n)"),
 ("bogosqrt step", "Nat.div(n, 4n), Nat.mul(i, 2n)", "Nat.div(n, 2n), Nat.mul(i, 2n)"),
 ("diagonal edge", "nat_pick(Nat.is_gt(x, 1n), Nat.sub(x, 1n), Nat.add(x, 1n))", "nat_pick(Nat.is_gt(x, 0n), Nat.sub(x, 1n), Nat.add(x, 1n))"),
]
MUT = [m for m in MUT if FILTER is None or FILTER.search(m[0])]
os.makedirs(W, exist_ok=True)
corpus = sorted(f for f in os.listdir(FZ) if f.startswith("c.") and f.endswith(".txt"))
oracle = {}
for f in corpus:
    oracle[f] = subprocess.run([f"{P}/fuzz/oracle", f"{FZ}/{f}"], capture_output=True, check=True).stdout


def trial(indexed):
    index, (name, old, new) = indexed
    if src.count(old) < 1:
        return name, "NOT FOUND", ""
    d = f"{W}/{index:02d}"
    os.makedirs(d, exist_ok=True)
    open(f"{d}/main.bend", "w").write(src.replace(old, new))
    b = subprocess.run(["bend", "main.bend", "-o", "m"], cwd=d, env=env, capture_output=True, text=True)
    if b.returncode:
        return name, "BUILD FAIL", b.stderr[-200:]
    for f in corpus:
        try:
            r = subprocess.run([f"{d}/m", "+RTS", "--threads", "1", "--gpu", "off", "-RTS", f"{FZ}/{f}"], capture_output=True, timeout=300)
        except subprocess.TimeoutExpired:
            return name, "KILLED", f + " (timeout)"
        if r.stdout != oracle[f]:
            return name, "KILLED", f
    return name, "SURVIVED", ""


survived = 0
with ThreadPoolExecutor(JOBS) as pool:
    for name, verdict, note in pool.map(trial, enumerate(MUT)):
        print(f"{verdict:8} {name} {note}", flush=True)
        survived += verdict != "KILLED"
print("survived:", survived, "of", len(MUT))
