"""A10b: every settled case's Lean statement against its key in Gordon's table.

For each case of instances.csv with a Lean name, at the git revision REF (default: the paper's baseline tag), finds the
named theorem in the Lean sources of that revision and checks that it states the case of the key `SDS(v,k,λ,[m1,…,mr])`:
- direct form `theorem T : [¬] HasSDS (ZMod m1 × … × ZMod mr) k λ`, no hypotheses: the factors (in order), k and λ equal
  the key's, and `¬` is there exactly when the status is `none`;
  (also with the group written `Grp [m1, …, mr]` and a binder for its `Fintype` instance);
- list form `theorem T {x : Row [× Cert]} (hx : x ∈ L) (inst : Fintype (Grp x.1.ms)) : ¬ @HasSDS (Grp x.1.ms) _ inst
  x.1.k x.1.lam`, no other hypotheses: the list `L` has an entry whose row is `⟨id, [m1,…,mr], k, λ⟩` with the case's id
  and the key's values, and the status is `none`.
Also checked: v = m1 ⋯ mr, each factor divides the next, and the theorem's module is in the import closure of the
library root (so the root build checks it). A text-level check of the sources, outside Lean's kernel.

Controls: with k or λ changed by 1, the group replaced by the cyclic one, or the status flipped, every case must be
rejected (asserted).

Run: python keycheck.py [REF]. Writes keycheck.json (summary, mismatches) here; method.py reads it.
"""
import csv
import io
import json
import math
import re
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import stats  # noqa: E402  (git helpers: tree, blobs, closure)

OUT = HERE / "keycheck.json"
BASELINE_DEFAULT = "signed-difference-sets/p2-baseline-8"
ROOT = stats.ROOT
NONE, EXISTS = "none", "exists"
DIRECT, LISTED = "direct", "list"
JOHNSON_CERTIFIED = "papers/P2/data/census/johnson_certified.tsv"  # relative to the problem folder

KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")
COMMENT_BLOCK = re.compile(r"/-.*?-/", re.S)
COMMENT_LINE = re.compile(r"--[^\n]*")
SCOPE = re.compile(r"^(namespace|section|end)\b[ \t]*(\S*)", re.M)
THEOREM = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected )*(?:theorem|lemma)\s+(\S+)", re.M)
LIST_DEF = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private )?(?:def|abbrev)\s+(\S+)\s*:\s*List\b[^\n]*:=\s*\[", re.M)
ROW = re.compile(r"^\s*\(?\s*⟨(\d+), \[([\d, ]*)\], (\d+), (-?\d+)⟩")
INT = r"\(?(-?\d+)(?: : ℤ)?\)?"
DIRECT_STMT = re.compile(rf"^:\s*(¬\s*)?HasSDS \(((?:ZMod \d+)(?: × ZMod \d+)*)\) (\d+) {INT}$")
GRP_STMT = re.compile(  # the group as `Grp [m1, …, mr]`, for every `Fintype` instance on it
    rf"^\(inst : Fintype \(Grp \[([\d, ]+)\]\)\) : (¬\s*)?@HasSDS \(Grp \[([\d, ]+)\]\) _ inst (\d+) {INT}$")
LIST_STMT = re.compile(
    r"^\{x : Row(?: × \w+)?\} \(hx : x ∈ ([\w.]+)\) \(inst : Fintype \(Grp x(\.1)?\.ms\)\) : "
    r"¬ @HasSDS \(Grp x(\.1)?\.ms\) _ inst x(\.1)?\.k x(\.1)?\.lam$")


def strip_comments(text: str) -> str:
    return COMMENT_LINE.sub("", COMMENT_BLOCK.sub("", text))


def declarations(text: str):
    """(full name, namespace, statement) of each theorem, and (full name, entries start) of each list definition."""
    events = [(m.start(), "scope", m) for m in SCOPE.finditer(text)]
    events += [(m.start(), "thm", m) for m in THEOREM.finditer(text)]
    events += [(m.start(), "list", m) for m in LIST_DEF.finditer(text)]
    stack: list[tuple[str, str]] = []  # (kind, name)
    thms, lists = [], []
    for _, kind, m in sorted(events, key=lambda e: e[0]):
        ns = ".".join(n for k, n in stack if k == "namespace")
        if kind == "scope":
            word, name = m.group(1), m.group(2)
            if word == "end":
                if stack:
                    stack.pop()
            else:
                stack.append((word, name))
        elif kind == "thm":
            end = text.find(":=", m.end())
            stmt = " ".join(text[m.end():end].split())
            thms.append((f"{ns}.{m.group(1)}" if ns else m.group(1), ns, stmt))
        else:
            lists.append((f"{ns}.{m.group(1)}" if ns else m.group(1), m.end()))
    return thms, lists


def rows_of(text: str, start: int) -> dict[int, tuple[list[int], int, int]]:
    out = {}
    for e in stats.list_entries(text[start:]):
        r = ROW.match(e)
        if r:
            ms = [int(x) for x in r.group(2).split(",") if x.strip()]
            assert int(r.group(1)) not in out, "an id twice in one list"
            out[int(r.group(1))] = (ms, int(r.group(3)), int(r.group(4)))
    return out


def main() -> None:
    ref = sys.argv[1] if len(sys.argv) > 1 else BASELINE_DEFAULT
    commit = stats.git("rev-parse", ref + "^{commit}").strip()
    inst = list(csv.DictReader(io.StringIO(stats.git("show", f"{commit}:./instances.csv"))))
    cases = [r for r in inst if r["lean"]]
    # the cases verified with Johnson's sets (data/census/johnson_certified.tsv: id, lean): a set, so status exists
    # (R156 F6: the paper calls them Lean theorems, so their statements are checked against their keys too)
    by_id = {r["id"]: r for r in inst}
    certified = list(csv.DictReader(io.StringIO(stats.git("show", f"{commit}:./{JOHNSON_CERTIFIED}")), delimiter="\t"))
    ours = {r["id"] for r in cases}  # a certified case that is also ours (N28227, Z111) is checked under its own name
    verified_johnson = [{**by_id[r["id"]], "lean": r["lean"], "status": "exists"} for r in certified if r["id"] not in ours]
    cases += verified_johnson
    files, by_sha = stats.imports_of(commit)
    imports, thm, lists, texts = {}, {}, {}, {}
    for sha, raw in stats.blobs(list(by_sha)):
        text = strip_comments(raw)
        for mod in by_sha[sha]:
            imports[mod] = [i for i in stats.IMPORT.findall(raw) if i.startswith(ROOT)]
            thms, ls = declarations(text)
            for name, ns, stmt in thms:
                thm.setdefault(name, []).append((mod, ns, stmt))
            for name, start in ls:
                lists.setdefault(name, []).append((mod, start))
            if ls:
                texts[mod] = text
    clo = stats.closure(imports)
    lists = {n: [c for c in cs if c[0] in clo] for n, cs in lists.items()}
    lists = {n: cs[0] for n, cs in lists.items() if len(cs) == 1}
    row_cache: dict[str, dict] = {}

    def check(cases: list[dict]) -> tuple[Counter, list[dict]]:
        forms, mismatches = Counter(), []
        for r in cases:
            why = verdict(r, forms)
            if why:
                mismatches.append({"id": r["id"], "key": r["key"], "lean": r["lean"], "why": why})
        return forms, mismatches

    def verdict(r: dict, forms: Counter) -> str | None:
        """None if the case's theorem states its key; else what is wrong."""
        m = KEY.fullmatch(r["key"])
        v, k, lam = map(int, m.group(1, 2, 3))
        ms = [int(x) for x in m.group(4).split(",")]
        num = int(r["id"][1:])
        if math.prod(ms) != v or any(b % a for a, b in zip(ms, ms[1:])) or r["status"] not in (NONE, EXISTS):
            return "key: v is not the product of the factors, they are not invariant factors, or the status is not settled"
        if r["lean"] not in thm:
            return "theorem not found"
        found = [t for t in thm[r["lean"]] if t[0] in clo]  # a name is unique within the root's closure (Lean checks it)
        if len(found) != 1:
            return f"{len(found)} declarations of the theorem in modules the root imports"
        mod, ns, stmt = found[0]
        d = DIRECT_STMT.match(stmt)
        g = GRP_STMT.match(stmt)
        if d or g:
            forms[DIRECT] += 1
            if d:
                neg, got = d.group(1), ([int(x) for x in re.findall(r"\d+", d.group(2))], int(d.group(3)), int(d.group(4)))
            else:
                neg, got = g.group(2), ([int(x) for x in g.group(3).split(",")], int(g.group(4)), int(g.group(5)))
                if g.group(1) != g.group(3):
                    return "the instance binder names another group"
            if got != (ms, k, lam):
                return f"statement {got} differs from the key"
            if (neg is not None) != (r["status"] == NONE):
                return "negation does not match the status"
            return None
        l = LIST_STMT.match(stmt)
        if not l:
            return f"statement of unknown form: {stmt[:200]}"
        forms[LISTED] += 1
        if len({l.group(i) for i in (2, 3, 4, 5)}) != 1:
            return "list form mixes x and x.1"
        name = next((c for c in (f"{ns}.{l.group(1)}", l.group(1), f"{ROOT}.{l.group(1)}") if c in lists), None)
        if name is None:
            return f"list {l.group(1)} not found (or not unique) in the modules the root imports"
        if name not in row_cache:
            lmod, start = lists[name]
            row_cache[name] = rows_of(texts[lmod], start)
        if r["status"] != NONE:
            return "list form proves nonexistence, the status is not none"
        if row_cache[name].get(num) != (ms, k, lam):
            return f"row {row_cache[name].get(num)} differs from the key"
        return None

    forms, mismatches = check(cases)
    # controls: a changed key must be rejected for every case
    def rekey(r: dict, dk: int = 0, dlam: int = 0, regroup: bool = False, flip: bool = False) -> dict:
        v, k, lam, ms = KEY.fullmatch(r["key"]).groups()
        if regroup:  # another group of the same order: the cyclic one, or Z_m x Z_m for v = m^2... only if it differs
            ms = v if "," in ms else None
        status = {NONE: EXISTS, EXISTS: NONE}[r["status"]] if flip else r["status"]
        return None if ms is None else {**r, "key": f"SDS({v},{int(k) + dk},{int(lam) + dlam},[{ms}])", "status": status}
    controls = {}
    for label, kw in (("k", {"dk": 1}), ("lambda", {"dlam": 1}), ("group", {"regroup": True}), ("status", {"flip": True})):
        changed = [c for c in (rekey(r, **kw) for r in cases) if c]
        rejected = len(check(changed)[1])
        assert rejected == len(changed), f"control {label}: {len(changed) - rejected} changed keys accepted"
        controls[label] = rejected
    out = {
        "ref": ref, "commit": commit,
        "cases": len(cases), "verified_johnson": len(verified_johnson), "direct": forms[DIRECT], "list": forms[LISTED],
        "theorems": len({r["lean"] for r in cases}),
        "lists": len(row_cache), "controls_rejected": controls,
        "mismatches": len(mismatches), "mismatch_list": mismatches,
    }
    OUT.write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({k: v for k, v in out.items() if k != "mismatch_list"}, indent=1))
    for mm in mismatches[:40]:
        print(json.dumps(mm))


if __name__ == "__main__":
    main()
