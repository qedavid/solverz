"""Our earliest public record of each case of the release: the first push (origin/main and origin/solve/<problem>
reflogs) at which the pushed state of our repository states the case's answer, in the case table (instances.csv) or in
a Lean theorem of any name without hypotheses, built or not (the user, 2026-12-05).

  ours.py <ref> <out.tsv>    <ref>: the commit the release is built from (its census and objects index)

Standard library only; run from inside the repository. Uses release.py's Lean reader.
"""
from __future__ import annotations

import csv
import io
import re
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import release as R  # noqa: E402

BRANCHES = ("origin/main", f"origin/solve/{R.PROBLEM.split('/')[-1]}")
PUSH = "update by push"


class Record:
    TABLE = "table"
    LEAN = "lean"


def pushes() -> list[tuple[str, str, str]]:
    """(date, commit, branch) of every push, oldest first."""
    out = []
    for b in BRANCHES:
        for ln in R.git("reflog", "show", "--date=iso", "--format=%H\t%gd\t%gs", f"refs/remotes/{b}").splitlines():
            commit, sel, msg = ln.split("\t")
            if msg == PUSH:
                out.append((re.search(r"@\{(\d{4}-\d\d-\d\d)", sel).group(1), commit, b))
    return sorted(out, key=lambda x: (x[0], R.git("log", "-1", "--format=%ct", x[1]).strip()))


LEAD = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable)\s+)*")
PLAIN = re.compile(r"^(?:theorem|lemma)\s+\S+\s*:\s*(.*)$", re.S)  # no hypotheses
LISTED = re.compile(r"^(?:theorem|lemma)\s+\S+\s*\{x : [^}]+\}\s*\(hx : x ∈ [\w'.]+\)\s*"
                    r"\(inst : Fintype \(Grp x(?:\.1)?\.ms\)\)\s*:")


def stated(decls: dict) -> set[tuple]:
    """(elementary divisors, k, λ, negated) of every case that a theorem of any name states without hypotheses:
    `¬ HasSDS G k λ` or `HasSDS G k λ` for a concrete G, or a row of a literal list."""
    out, lists = set(), {}
    for name, d in decls.items():
        if d.kind not in ("theorem", "lemma"):
            continue
        st = LEAD.sub("", " ".join(d.statement().split()))
        if (m := PLAIN.match(st)) and (h := R.DIRECT_HAS.fullmatch(m.group(1).strip())):
            ms = R.parse_group(h.group(2))
            if ms:
                lam = int(R.INT_LIT.search(h.group(4).replace(" ", "")).group(0))
                out.add((tuple(R.canonical(ms)), int(h.group(3)), lam, bool(h.group(1))))
        elif LISTED.match(st) and (h := R.LIST_HAS.search(st)) and (m := R.LIST_STMT.search(st)):
            lst = R.resolve(decls, name.rsplit(".", 1)[0], m.group(1))
            if lst is None:
                continue
            if id(lst) not in lists:
                lists[id(lst)] = R.list_rows(lst) or {}
            for ms, k, lam in lists[id(lst)].values():
                out.add((tuple(R.canonical(ms)), k, lam, bool(h.group(1))))
    return out


def lean_files(commit: str) -> dict[str, str]:
    path = f"{R.PROBLEM}/lean"
    if not R.git("ls-tree", commit, "--", path).strip():
        return {}
    data = R.gitb("archive", "--format=tar", commit, "--", path)
    out = {}
    with tarfile.open(fileobj=io.BytesIO(data)) as t:
        for m in t.getmembers():
            if m.isfile() and m.name.endswith(".lean"):
                out[m.name] = t.extractfile(m).read().decode("utf-8", errors="replace")
    return out


def main(ref: str, out_path: Path) -> None:
    cases = list(csv.DictReader(io.StringIO(R.git("show", f"{ref}:{R.PROBLEM}/papers/P2/data/cases.tsv")),
                                delimiter="\t"))
    todo = {}  # key -> (case id or None, theorem, group, k, λ, answer)
    for r in cases:
        if r["lean"] and r["solution"]:  # the release's rows: our Solutions
            v, k, lam, ms = R.parse_key(r["key"])
            todo[r["key"]] = (int(r["id"][1:]), r["lean"], ms, k, lam, R.Answer(r["status"]))
    for o in R.objects_index_text(R.git("show", f"{ref}:{R.PROBLEM}/objects/_objects.md")):
        if o[6].strip("`").startswith(R.BEYOND_PREFIX):
            head = R.git("show", f"{ref}:{R.PROBLEM}/objects/{o[1].split('](')[1].rstrip(')')}").splitlines()[0]
            hm = R.SET_HEAD.fullmatch(head.strip())
            ms = [int(c) for c in hm.group(1)[1:].split("xC")]
            v, k, lam = int(hm.group(2)), int(hm.group(3)), int(hm.group(4))
            todo[R.make_key(v, k, lam, ms)] = (None, f"{R.LIB}.{o[6].strip('`')}", ms, k, lam, R.Answer.EXISTS)
    found: dict[str, tuple[str, str, str, str]] = {}
    last_tree = None
    decls: dict = {}
    said: set = set()
    for date, commit, branch in pushes():
        left = {k_: t for k_, t in todo.items() if k_ not in found}
        if not left:
            break
        table = R.git("show", f"{commit}:{R.PROBLEM}/instances.csv") if R.git(
            "ls-tree", commit, "--", f"{R.PROBLEM}/instances.csv").strip() else ""
        status = {r["key"]: r.get("status", "") for r in csv.DictReader(io.StringIO(table))} if table else {}
        tree = R.git("ls-tree", commit, "--", f"{R.PROBLEM}/lean").strip()
        if tree != last_tree:
            decls = R.index_lean(lean_files(commit)) if tree else {}
            said = stated(decls)
            last_tree = tree
        lists: dict = {}
        n0 = len(found)
        for key, (rid, theorem, ms, k, lam, answer) in left.items():
            if status.get(key) == answer:
                found[key] = (date, commit, branch, Record.TABLE)
            elif decls and ((tuple(R.canonical(ms)), k, lam, answer == R.Answer.NONE) in said
                            or R.check_theorem(decls, lists, theorem, rid, ms, k, lam, answer) == ""):
                found[key] = (date, commit, branch, Record.LEAN)
        print(f"{date} {commit[:8]} {branch}: {len(decls):,} declarations, {len(found) - n0:,} new", flush=True)
    with open(out_path, "w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["key", "date", "commit", "branch", "record"])
        for key in sorted(found, key=lambda x: (found[x][0], x)):
            w.writerow([key, *found[key]])
    print(f"{len(found):,} of {len(todo):,} cases public before this release; {out_path}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    main(sys.argv[1], Path(sys.argv[2]))
