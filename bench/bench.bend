# bench: run main.bend's diff over a batch of cases in parallel and time it.
# The case file is main.bend's format. The cases go into a perfect binary
# tree in file order, and one parallel let per node forks the two halves.
# bench/prepare.py orders the cases so that the halves have equal work.
#
# Output: main.bend's output on stdout, then on stderr one line
# "ms <parse> <diff> threads <n>" (milliseconds, from IO.now).
#
#   bend bench/bench.bend -o bench/xbench
#   ./bench/xbench +RTS --threads 1 --gpu off -RTS cases.txt cpu
#   ./bench/xbench cases.txt gpu       # the diff is one ! call

import Base
import ../main.bend as Xd

type Cases is Data:
  CNone{}
  CLeaf{f: Xd.Flags, a: List<&2, Xd.Rec>, b: List<&2, Xd.Rec>}
  CNode{l: Cases, r: Cases}

type Res is Data:
  RNone{}
  RLeaf{o: Xd.Out}
  RNode{l: Res, r: Res}

# the first k cases of the numbers, as leaves, in file order
def leaves(k: Nat, c: Xd.C, acc: List<&2, Cases>) -> List<&2, Cases>:
  match k c:
    case 0n _:
      List.reverse(&2, Cases, acc)
    case 1n+p Xd.C{f, a, b, rest}:
      leaves(p, Xd.parse(rest), CLeaf{f, a, b} <> acc)

# one tree level: join neighbours, pad an odd end with CNone
def pair_up(xs: List<&2, Cases>) -> List<&2, Cases>:
  match xs:
    case x <> y <> t:
      CNode{x, y} <> pair_up(t)
    case x <> Nil{}:
      CNode{x, CNone{}} <> Nil{}
    case Nil{}:
      Nil{}

def levels(f: Nat, xs: List<&2, Cases>) -> Cases:
  match f xs:
    case _ Nil{}:
      CNone{}
    case _ x <> Nil{}:
      x
    case 0n x <> _:
      x
    case 1n+p ys:
      levels(p, pair_up(ys))

def run_tree(t: Cases) -> Res:
  match t:
    case CNone{}:
      RNone{}
    case CLeaf{f, a, b}:
      RLeaf{Xd.diff.full(f, a, b)}
    case CNode{l, r}:
      x y = run_tree(l) run_tree(r)
      RNode{x, y}

def run_on(gpu: Bool, t: Cases) -> Res:
  match gpu:
    case True{}:
      run_tree!(t)
    case False{}:
      run_tree(t)

def emit(r: Res) -> IO(Unit):
  match r:
    case RNone{}:
      IO.pure(Unit, Unit{})
    case RLeaf{o}:
      IO.write(Xd.show_out(o))
    case RNode{x, y}:
      do IO<Unit>:
        emit(x)
        emit(y)

def bench(gpu: Bool, +t0: Nat, xs: List<&2, Nat>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.die(Unit, 2, "empty case file")
    case +count <> t:
      do IO<Unit>:
        cs : Cases = levels(count, leaves(count, Xd.parse(t), Nil{}))
        +t1 : Nat <- IO.now()
        r : Res <- IO.pure(Res, run_on(gpu, cs))
        t2 : Nat <- IO.now()
        n : U32 <- IO.thread_count()
        emit(r)
        IO.print_err("ms " ++ Nat.show(Nat.sub(t1, t0)) ++ " " ++ Nat.show(Nat.sub(t2, t1)) ++ " threads " ++ U32.show(n))

def bench.read(gpu: Bool, +t0: Nat, r: Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Unit):
  match r:
    case Fail{e}:
      IO.die(Unit, 1, "cannot read the case file")
    case Done{bytes}:
      bench(gpu, t0, Xd.nums(bytes, 0n, False{}, Nil{}))

def bench.close(gpu: Bool, +t0: Nat, p: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Unit):
  (f, r) = p
  do IO<Unit>:
    File.close(f)
    bench.read(gpu, t0, r)

def bench.open(gpu: Bool, r: Result<&1, &1, U32 & String, File>) -> IO(Unit):
  match r:
    case Fail{e}:
      IO.die(Unit, 1, "cannot open the case file")
    case Done{f}:
      do IO<Unit>:
        t0 : Nat <- IO.now()
        p : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, 2147483647)
        bench.close(gpu, t0, p)

def gpu_of(rest: List<String>) -> Bool:
  match rest:
    case m <> _:
      String.eq(m, "gpu")
    case Nil{}:
      False{}

def start.open(gpu: Bool, path: String) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    bench.open(gpu, r)

def start(args: List<String>) -> IO(Unit):
  match args:
    case _ <> p <> rest:
      start.open(gpu_of(rest), p)
    case _:
      IO.die(Unit, 2, "usage: xbench cases.txt [cpu|gpu]")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    start(args)
