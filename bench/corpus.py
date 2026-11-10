"""Extract file pairs from a git repository for the benchmark.

Usage:
  corpus.py bun-port <bun.git> <base> <head> <out>   old foo.zig -> new foo.rs
  corpus.py bun-edit <bun.git> <base> <head> <out>   files changed in place
  corpus.py git-log  <git.git> <count> <out>         files changed by the last
                                                     <count> non-merge commits

Writes <out>/a/<k>, <out>/b/<k> (k = 00000, 00001, ...) and <out>/pairs.tsv
with "k<TAB>old<TAB>new". `git diff --no-index <out>/a <out>/b` then diffs
pair k with pair k. Binary blobs (a NUL byte) and equal pairs are skipped,
because git does not run xdiff on them.
"""
import os
import subprocess
import sys


def git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], check=True,
                          capture_output=True).stdout


def blobs(repo, specs):
    """Read objects in one `git cat-file --batch` call."""
    out = subprocess.run(["git", "-C", repo, "cat-file", "--batch"], check=True,
                         input="".join(s + "\n" for s in specs).encode(),
                         capture_output=True).stdout
    res, at = [], 0
    for _ in specs:
        nl = out.index(b"\n", at)
        size = int(out[at:nl].split()[2])
        res.append(out[nl + 1:nl + 1 + size])
        at = nl + 1 + size + 1
    return res


def changes(repo, base, head):
    raw = git(repo, "diff-tree", "-r", "--no-renames", "-z", base, head)
    parts = raw.split(b"\0")
    i = 0
    while i + 1 < len(parts):
        meta, path = parts[i].decode(), parts[i + 1].decode()
        i += 2
        _, _, a, b, status = meta.lstrip(":").split()
        yield status, path, a, b


def write(out, pairs, repo):
    """pairs: list of (old spec, new spec, label). Skip binary and equal."""
    os.makedirs(f"{out}/a")
    os.makedirs(f"{out}/b")
    data = blobs(repo, [p for a, b, _ in pairs for p in (a, b)])
    k = 0
    with open(f"{out}/pairs.tsv", "w") as tsv:
        for j, (_, _, label) in enumerate(pairs):
            old, new = data[2 * j], data[2 * j + 1]
            if old == new or b"\0" in old or b"\0" in new:
                continue
            name = f"{k:05d}"
            with open(f"{out}/a/{name}", "wb") as f:
                f.write(old)
            with open(f"{out}/b/{name}", "wb") as f:
                f.write(new)
            tsv.write(f"{name}\t{label}\n")
            k += 1
    print(f"{out}: {k} pairs, {len(pairs) - k} skipped")


def main():
    kind = sys.argv[1]
    if kind in ("bun-port", "bun-edit"):
        repo, base, head, out = sys.argv[2:6]
        ch = list(changes(repo, base, head))
        if kind == "bun-edit":
            pairs = [(a, b, f"{p}\t{p}") for s, p, a, b in ch if s == "M"]
        else:
            old = {p[:-4]: p for p in git(repo, "ls-tree", "-r", "--name-only", "-z", base)
                   .decode().split("\0") if p.endswith(".zig")}
            pairs = [(f"{base}:{old[p[:-3]]}", b, f"{old[p[:-3]]}\t{p}")
                     for s, p, _, b in ch if s == "A" and p.endswith(".rs") and p[:-3] in old]
    elif kind == "git-log":
        repo, count, out = sys.argv[2:5]
        raw = git(repo, "log", "--no-merges", f"-n{count}", "--raw", "--no-renames",
                  "--no-abbrev", "--format=C %H", "HEAD").decode()
        pairs, commit = [], ""
        for line in raw.splitlines():
            if line.startswith("C "):
                commit = line[2:12]
            elif line.startswith(":"):
                meta, path = line[1:].split("\t", 1)
                _, _, a, b, status = meta.split()
                if status == "M":
                    pairs.append((a, b, f"{commit}:{path}\t{commit}:{path}"))
    else:
        sys.exit(__doc__)
    write(out, pairs, repo)


main()
