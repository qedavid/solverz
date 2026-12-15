"""Writes sds-update-schneider.json: the entries of D. M. Gordon's sds.json (version 2.0, commit 0363d5b8) that this
paper decides, in his format, as a dict to update his dict with. Only cases v2.0 lists as Open: the cases settled here
(census `ours`: with a set "Yes", without "No") and those published results decide (census `published`, Table 6).

    python -I export.py <Gordon's sds.json> [--out <file>]

Reads committed data only: data/cases.tsv (census.py), objects/ (the sets, linked by objects/_objects.md), the
paper's method names (existence.py: Table 4 for sets; overview.py: Table 13 for the criteria), corrections.md and
data/census/literature.tsv (the published sources), and Gordon's file for his keys and their order. Deterministic."""
import argparse
import csv
import importlib.util
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
P2 = HERE.parents[1]
PROBLEM = P2.parents[1]
CASES_TSV = P2 / "data" / "cases.tsv"
METHODS_TSV = P2 / "data" / "existence" / "methods.tsv"
LITERATURE_TSV = P2 / "data" / "census" / "literature.tsv"
OBJECTS = PROBLEM / "objects"
OBJECTS_MD = OBJECTS / "_objects.md"
CORRECTIONS_MD = PROBLEM / "corrections.md"
OUT = HERE / "sds-update-schneider.json"

KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")
OBJECT_ROW = re.compile(r"^\| (O\d+) \|[^|]*\|[^|]*\| ([^|]*) \|", re.M)  # ID | File | Object | Instance
OBJECT_HEAD = re.compile(r"(\S+) \((\d+),(-?\d+),(-?\d+)\)")  # C7xC21 (147,105,56)
CORRECTION_ROW = re.compile(r"^\| (N\d[^|]*)\|[^|]*\|[^|]*\| ([^|]*)\|", re.M)  # Instances | Source says | What holds | Evidence
SIGN = {"+": 1, "-": -1}


class Census:
    """data/cases.tsv `census` values exported."""
    OURS = "ours"  # settled here
    PUBLISHED = "published"  # open in v2.0, decided by published results (Table 6)


class Status:
    """Gordon's status words, and ours (data/cases.tsv `status`, `gordon_v2.0`)."""
    OPEN = "Open"
    YES, NO = "Yes", "No"
    OF_OURS = {"exists": YES, "none": NO}


AUTHOR = "Schneider 2026"
OURS_COMMENT = AUTHOR + ", {method} (Lean: {lean})"
PUBLISHED_COMMENT = "{source}; verified in Lean: {lean}"


@dataclass(frozen=True)
class Published:
    """A published result that decides cases open in v2.0: how corrections.md names it, and how we cite it."""
    evidence: str  # the start of corrections.md's Evidence cell
    status: str
    source: str


PUBLISHED = (
    Published("Gordon's paper Prop 2.3", Status.YES, "Gordon 2023, Prop. 2.3 (Paley with zero)"),
    Published("He–Chen–Ge Prop 5.5(2)", Status.YES, "He-Chen-Ge 2024, Prop. 5.5(2) (quartic residue classes)"),
    Published("He–Chen–Ge Thm 4.1 at m = 2", Status.YES,
              "He-Chen-Ge 2024, Thm. 4.1 at m = 2 with x_1 = 0 (the printed Example 4.2 is not a signed set)"),
    Published("Delsarte–Goethals–Seidel 1971", Status.NO,
              "Delsarte-Goethals-Seidel 1971, Sec. 2 remark (ii) (one zero, k = v-1: n = 1 mod 4 forces s = 0 or "
              "n = m^2 with m | s and m | v)"),
)
LITERATURE = {"fmx": Published("", Status.YES, "Feng-Momihara-Xiang 2016, Table 1 (three-valued Gauss periods)")}

# The paper's method names in LaTeX -> plain text. Parenthesized references are dropped; the rest is replaced in order.
TEX_DROP = re.compile(r"\s*\((?:Result|Theorems?|Example)~\\ref\{[^}]*\}(?:, \\ref\{[^}]*\})*\)|~\\cite\{[^}]*\}")
TEX_PLAIN = (
    (r"Theorem~\ref{thm:inertia}", "Theorem 6.7 of the paper"),  # its number in P2-v1; regenerate if it changes
    (r"\mathbb{Z}", "Z"), (r"\alpha\bar\alpha", "alpha conj(alpha)"), (r"\chi", "chi"), (r"\lambda", "lambda"),
    (r"\,\|\,", " || "), (r"\mid", " | "), (r"\times", " x "), ("$", ""), ("{", ""), ("}", ""),
)


def load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def plain(tex: str) -> str:
    out = TEX_DROP.sub("", tex)
    for a, b in TEX_PLAIN:
        out = out.replace(a, b)
    out = re.sub(r" +", " ", out).strip()
    assert not re.search(r"[\\$~{}]", out), (tex, out)
    return out


def read_tsv(path: Path) -> list[dict]:
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def factors(key: str) -> list[int]:
    return [int(m) for m in KEY.fullmatch(key).group(4).split(",")]


def prime_powers(m: int) -> list[tuple[int, int]]:
    out, p = [], 2
    while p * p <= m:
        e = 0
        while m % p == 0:
            m, e = m // p, e + 1
        if e:
            out.append((p, e))
        p += 1
    return out + ([(m, 1)] if m > 1 else [])


def isomorphism(ours: list[int], his: list[int]):
    """A map from our coordinates (factors `ours`) to Gordon's (factors `his`) of the same abelian group: both split by
    the Chinese remainder theorem into cyclic groups of prime-power order, matched by prime and order."""
    def parts(fs: list[int]) -> dict[int, list[tuple[int, int]]]:  # p -> [(p^e, factor index)], largest first
        out: dict[int, list[tuple[int, int]]] = {}
        for i, m in enumerate(fs):
            for p, e in prime_powers(m):
                out.setdefault(p, []).append((p ** e, i))
        return {p: sorted(v, key=lambda t: (-t[0], t[1])) for p, v in out.items()}

    a, b = parts(ours), parts(his)
    assert {p: [q for q, _ in v] for p, v in a.items()} == {p: [q for q, _ in v] for p, v in b.items()}, (ours, his)
    # his factor j <- [(q, our factor i, CRT idempotent of Z_q in Z_{his[j]})]
    pieces: list[list[tuple[int, int, int]]] = [[] for _ in his]
    for p in a:
        for (q, i), (_, j) in zip(a[p], b[p]):
            rest = his[j] // q
            pieces[j].append((q, i, rest * pow(rest, -1, q) % his[j]))
    return lambda x: [sum((x[i] % q) * u for q, i, u in ps) % m for ps, m in zip(pieces, his)]


def object_of() -> dict[str, str]:
    """Case id -> object id, from the Instance column of objects/_objects.md."""
    out: dict[str, str] = {}
    for obj, inst in OBJECT_ROW.findall(OBJECTS_MD.read_text(encoding="utf-8")):
        for n in re.findall(r"N\d+", inst):
            assert n not in out, n
            out[n] = obj
    return out


def read_set(obj: str, key: str) -> tuple[list[tuple[int, ...]], list[tuple[int, ...]]]:
    """The plus and minus elements of an object, in the coordinates of our key (checked against its header)."""
    lines = (OBJECTS / f"{obj}.txt").read_text(encoding="utf-8").split("\n")
    head = OBJECT_HEAD.fullmatch(lines[0].strip())
    v, k, lam, _ = KEY.fullmatch(key).groups()
    assert head and head.group(2, 3, 4) == (v, k, lam), (obj, key)
    assert [int(c) for c in head.group(1).replace("C", "").split("x")] == factors(key), (obj, key)
    plus, minus = [], []
    for line in filter(None, (l.strip() for l in lines[1:])):
        *coords, sign = line.split()
        (plus if SIGN[sign] > 0 else minus).append(tuple(int(c) for c in coords))
    assert len(plus) + len(minus) == int(k), obj
    return plus, minus


def published_source() -> dict[str, Published]:
    """Case id -> the published result that decides it: corrections.md's rows, and the sets in print (literature.tsv)."""
    out: dict[str, Published] = {}
    for ids, evidence in CORRECTION_ROW.findall(CORRECTIONS_MD.read_text(encoding="utf-8")):
        hits = [p for p in PUBLISHED if evidence.strip().startswith(p.evidence)]
        for n in re.findall(r"N\d+", ids):
            if hits:
                out[n] = hits[0]
    for r in read_tsv(LITERATURE_TSV):
        assert r["id"] not in out, r["id"]
        out[r["id"]] = LITERATURE[r["source"]]
    return out


def table13_names(rows: list[dict]) -> dict[str, str]:
    """Case id -> the name of its row in Table 13 (overview.py: the criterion its Lean proof uses), plain text."""
    sys.path.insert(0, str(P2))  # overview.py imports appendix.py
    ov = load("p2_overview", P2 / "overview.py")
    crits = [c for f in ov.FAMILIES for c in (*f.main, *ov.EXTRA_MAIN.get(f.section, ()), *f.appendix)]
    crits += [*ov.SEARCH_ROWS, *ov.CONSTRUCTION_ROWS]
    out: dict[str, str] = {}
    for c in crits:
        for r in ov.credited(c, rows):
            assert r["id"] not in out, r["id"]
            out[r["id"]] = plain(c.name)
    return out


def table4_names() -> dict[str, str]:
    """methods.tsv method class -> its name in Table 4 (existence.py), plain text."""
    ex = load("p2_existence", P2 / "existence.py")
    return {cls: plain(name) for _, cls, _, name in ex.CLASSES}


def entry(status: str, comment: str, sets: list | None) -> dict:
    return {"status": status, "comment": comment} | ({"sets": sets} if sets is not None else {})


def dump(entries: dict[str, dict]) -> str:
    """Gordon's layout: top-level keys unindented, fields by 4, one set per line by 8."""
    blocks = []
    for key, e in entries.items():
        lines = [f'    "status": {json.dumps(e["status"])}', f'    "comment": {json.dumps(e["comment"])}']
        if "sets" in e:
            lines.append('    "sets": [\n' + ",\n".join("        " + json.dumps(s) for s in e["sets"]) + "\n    ]")
        blocks.append(f"{json.dumps(key)}: {{\n" + ",\n".join(lines) + "\n}")
    return "{\n" + ",\n".join(blocks) + "\n}\n"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("sds_json", type=Path, help="Gordon's sds.json (version 2.0)")
    ap.add_argument("--out", type=Path, default=OUT)
    a = ap.parse_args()
    gordon = json.loads(a.sds_json.read_text(encoding="utf-8"))
    derive = load("p2_derive", P2 / "data" / "census" / "derive.py")
    his_key = {}
    for k in gordon:
        assert derive.normal_key(k) not in his_key, k
        his_key[derive.normal_key(k)] = k

    rows = [r for r in read_tsv(CASES_TSV) if r["census"] in (Census.OURS, Census.PUBLISHED)]
    ours = [r for r in rows if r["census"] == Census.OURS]
    criterion, method = table13_names(ours), table4_names()
    method_of = {r["id"]: r["method_class"] for r in read_tsv(METHODS_TSV)}
    obj, source = object_of(), published_source()

    out: dict[str, dict] = {}
    for r in rows:
        key = his_key[r["key"]]
        assert gordon[key]["status"] == Status.OPEN == r["gordon_v2.0"] and r["lean"], r["id"]
        status = Status.OF_OURS[r["status"]]
        if r["census"] == Census.OURS:
            name = method[method_of[r["id"]]] if status == Status.YES else criterion[r["id"]]
            comment = OURS_COMMENT.format(method=name, lean=r["lean"])
        else:
            assert source[r["id"]].status == status, r["id"]
            comment = PUBLISHED_COMMENT.format(source=source[r["id"]].source, lean=r["lean"])
        sets = None
        if status == Status.YES:
            to_his, cyclic = isomorphism(factors(r["key"]), factors(key)), len(factors(key)) == 1
            conv = [sorted(to_his(x) for x in part) for part in read_set(obj[r["id"]], r["key"])]
            sets = [[[x[0] for x in part] if cyclic else part for part in conv]]
        out[key] = entry(status, comment, sets)
    a.out.write_text(dump({k: out[k] for k in gordon if k in out}), encoding="utf-8", newline="\n")
    print(f"{a.out.name}: {len(out)} entries", {s: sum(e['status'] == s for e in out.values())
                                                for s in (Status.YES, Status.NO)})


if __name__ == "__main__":
    main()
