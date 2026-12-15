"""Statistics of the Lean library at the P2 baseline tag, and build times from scratch/*.log.

Run: python stats.py (from anywhere). Reads git blobs one at a time (low memory). Writes stats.json here.
Copied from scratch/p2-work/a10a/ (2026-11-28); stats.json is that run's output, PROBLEM adjusted to this folder.
Definitions:
- row module: a module in the root's import closure under a `*Rows*` folder/file or `Answer`.
- case: a key `N<id>` settled in a row module: an entry of a `def ... : List ... := [...]` whose first integer
  is the id, a declaration named `n<id>_...`, or a file `Answer/N<id>.lean`.
- certificate size of a case: bytes of its list entries + its `n<id>_` declarations + its Answer file.
- build time: `Built <Module> (<N>s)` lines; per module the newest log (by mtime) that built it.
"""
import csv
import io
import json
import re
import statistics
import subprocess
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parents[3]  # papers/P2/data/method -> the problem folder
SCRATCH = PROBLEM / "scratch"
BASELINE = "signed-difference-sets/p2-baseline"
HEAD = "HEAD"
ROOT = "SignedDifferenceSets"
BUILT = re.compile(r"Built (\S+) \((\d+)s\)")
PEAK = re.compile(r"^(\S+): exit (\d+), (\d+) s, peak ([\d,]+) GB", re.M)
IMPORT = re.compile(r"^(?:public |private )?import (\S+)", re.M)
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma|def|abbrev)\s+(\S+)", re.M)
CASE_DECL = re.compile(r"^[nN](\d+)(?=_|$)")
LIST_DEF = re.compile(r"^(?:private )?(?:def|abbrev) (\S+)\s*:\s*List\b[^\n]*:=\s*\[", re.M)
TOP = re.compile(r"\n(?=\S)")
FIRST_INT = re.compile(r"\d+")
NODES = re.compile(r"(\d[\d,]*) nodes")
SDS_STMT = re.compile(r"HasSDS")
DAY = 86400


def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=PROBLEM, check=True, capture_output=True, encoding="utf-8").stdout


def module_of(path: str) -> str:
    return path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")


def is_row_module(mod: str) -> bool:
    parts = mod.split(".")
    return len(parts) > 1 and (parts[1] == "Answer" or any("Rows" in p for p in parts[1:]))


def tree(rev: str) -> dict[str, tuple[str, int]]:
    out = {}
    for line in git("ls-tree", "-r", "-l", rev, "--", "lean/").splitlines():
        meta, path = line.split("\t")
        _, _, sha, size = meta.split()
        if path.endswith(".lean"):
            out[module_of(path)] = (sha, int(size))
    return out


def blobs(shas):
    proc = subprocess.Popen(["git", "cat-file", "--batch"], cwd=PROBLEM, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    for sha in shas:
        proc.stdin.write((sha + "\n").encode())
        proc.stdin.flush()
        size = int(proc.stdout.readline().split()[2])
        data = proc.stdout.read(size)
        proc.stdout.read(1)
        yield sha, data.decode("utf-8", errors="replace")
    proc.stdin.close()
    proc.wait()


def closure(imports: dict[str, list[str]]) -> set[str]:
    seen, stack = set(), [ROOT]
    while stack:
        m = stack.pop()
        if m not in seen and m in imports:
            seen.add(m)
            stack += imports[m]
    return seen


def list_entries(body: str):
    """Top-level entries of a list literal starting right after '['; stops at the matching ']'."""
    depth, start = 0, 0
    for i, ch in enumerate(body):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            if depth == 0:
                yield body[start:i]
                return
            depth -= 1
        elif ch == "," and depth == 0:
            yield body[start:i]
            start = i + 1


CASE_COMPONENT = re.compile(r"^N(\d+)")
ROW_ENTRY = re.compile(r"^\s*\(?\s*⟨(\d+), \[")


def case_bytes(mod: str, text: str, ids: set[str], acc: dict[str, int], where: dict[str, set]) -> None:
    """Adds certificate bytes per case id (see module doc); bytes not attributable go to '_shared'."""
    def add(key: str, n: int) -> None:
        key = key if key in ids else "_shared"
        acc[key] += n
        where[key].add(mod)
    for comp in mod.split(".")[2:]:
        m = CASE_COMPONENT.match(comp)
        if m and "N" + m.group(1) in ids:
            add("N" + m.group(1), len(text.encode()))
            return
    used = 0
    for m in LIST_DEF.finditer(text):
        for e in list_entries(text[m.end():]):
            r = ROW_ENTRY.match(e)
            if r and "N" + r.group(1) in ids:
                add("N" + r.group(1), len(e.strip().encode()))
                used += len(e.strip().encode())
    for block in TOP.split(text):
        d = DECL.match(block)
        if d:
            c = CASE_DECL.match(d.group(2))
            if c and "N" + c.group(1) in ids:
                add("N" + c.group(1), len(block.encode()))
                used += len(block.encode())
    acc["_shared"] += len(text.encode()) - used


def last_change(rev: str) -> dict[str, int]:
    out, t = {}, None
    for line in git("log", "--format=@%ct", "--name-only", rev, "--", "lean/").splitlines():
        if line.startswith("@"):
            t = int(line[1:])
        elif line.endswith(".lean"):
            out.setdefault(module_of(line), t)
    return out


def log_times():
    best, peaks, nlogs = {}, [], 0
    for log in SCRATCH.glob("*.log"):
        text = log.read_text(encoding="utf-8", errors="replace")
        mt = log.stat().st_mtime
        nlogs += log.name.startswith("build-")
        for mod, sec in BUILT.findall(text):
            if mod not in best or mt > best[mod][1]:
                best[mod] = (int(sec), mt, log.name)
        peaks += [(float(gb.replace(",", ".")), mod, int(code), int(s), log.name) for mod, code, s, gb in PEAK.findall(text)]
    return best, peaks, nlogs


def coverage(mods, best, changed):
    """Log coverage of `mods`; times above DAY are lake artefacts (a job cannot take days) and are left out."""
    cov = {m: best[m] for m in mods if m in best}
    bogus = {m: v for m, v in cov.items() if v[0] > DAY}
    ok = {m: v for m, v in cov.items() if m not in bogus}
    strict = {m for m, v in cov.items() if v[1] >= changed.get(m, 0)}
    return {
        "modules": len(mods), "with_log_time": len(cov), "log_newer_than_last_commit": len(strict),
        "bogus_times": [(m, v[0], v[2]) for m, v in bogus.items()],
        "sum_seconds": sum(v[0] for v in ok.values()),
        "sum_seconds_rows": sum(v[0] for m, v in ok.items() if is_row_module(m)),
        "median_seconds": statistics.median(v[0] for v in ok.values()),
        "top": [(m, v[0], v[2]) for m, v in sorted(ok.items(), key=lambda kv: -kv[1][0])[:12]],
        "no_log_rows": sum(1 for m in mods if m not in best and is_row_module(m)),
        "no_log_other": sum(1 for m in mods if m not in best and not is_row_module(m)),
        "no_log_sample": sorted(m for m in mods if m not in best)[:8],
        "root_logged": ROOT in best,
    }


def imports_of(rev: str):
    files = tree(rev)
    by_sha = defaultdict(list)
    for mod, (sha, _) in files.items():
        by_sha[sha].append(mod)
    return files, by_sha


def main() -> None:
    inst = list(csv.DictReader(io.StringIO(git("show", f"{BASELINE}:./instances.csv"))))
    lean_rows = [r for r in inst if r["lean"]]
    ids = {r["id"] for r in lean_rows}
    files, by_sha = imports_of(BASELINE)
    imports, sds_thms, nodes = {}, {}, []
    acc, where = defaultdict(int), defaultdict(set)
    for sha, text in blobs(list(by_sha)):
        for mod in by_sha[sha]:
            imports[mod] = [i for i in IMPORT.findall(text) if i.startswith(ROOT)]
            if is_row_module(mod):
                sds_thms[mod] = sum(1 for b in TOP.split(text) if (d := DECL.match(b)) and d.group(1) in ("theorem", "lemma")
                                    and SDS_STMT.search(b.split(":=")[0]))
                nodes += [(int(x.replace(",", "")), mod) for x in NODES.findall(text)]
                c_acc, c_where = defaultdict(int), defaultdict(set)
                case_bytes(mod, text, ids, c_acc, c_where)
                for k, v in c_acc.items():
                    acc[(k, mod)] += v
    clo = closure(imports)
    rows = sorted(m for m in clo if is_row_module(m))
    per_case, cases_of = defaultdict(int), defaultdict(set)
    shared = 0
    for (k, mod), v in acc.items():
        if mod not in clo:
            continue
        if k == "_shared":
            shared += v
        else:
            per_case[k] += v
            cases_of[mod].add(k)
    sizes = sorted(per_case.values())
    share = defaultdict(float)
    for mod, ks in cases_of.items():
        for k in ks:
            share[k] += files[mod][1] / len(ks)
    share_sizes = sorted(share.values())
    top_share = sorted(share.items(), key=lambda kv: -kv[1])[:10]
    top_cases = sorted(per_case.items(), key=lambda kv: -kv[1])[:10]
    lean_mod = lambda r: ".".join(r["lean"].split(".")[:-1])
    lean_in_clo = sum(1 for r in lean_rows if lean_mod(r) in clo)
    head_files, by_sha_h = imports_of(HEAD)
    head_imports = {}
    for sha, text in blobs(list(by_sha_h)):
        for mod in by_sha_h[sha]:
            head_imports[mod] = [i for i in IMPORT.findall(text) if i.startswith(ROOT)]
    head_clo = closure(head_imports)
    best, peaks, nlogs = log_times()
    base_cov = coverage(clo, best, last_change(BASELINE))
    base_cov["top"] = [(m, sec, log, len(cases_of.get(m, ()))) for m, sec, log in base_cov["top"]]
    row_sizes = sorted(files[m][1] for m in rows)
    single = [(m, best[m][0]) for m in rows if len(cases_of.get(m, ())) == 1 and m in best and best[m][0] <= DAY]
    out = {
        "baseline": BASELINE, "baseline_commit": git("rev-parse", "--short", BASELINE + "^{commit}").strip(),
        "head_commit": git("rev-parse", "--short", HEAD).strip(),
        "lean_files": len(files), "lean_bytes": sum(s for _, s in files.values()),
        "closure_modules": len(clo), "closure_bytes": sum(files[m][1] for m in clo),
        "row_modules": len(rows), "row_bytes": sum(row_sizes),
        "row_module_bytes_max": (max(row_sizes), max(rows, key=lambda m: files[m][1])),
        "row_module_bytes_median": statistics.median(row_sizes),
        "answer_modules": sum(1 for m in rows if m.split(".")[1] == "Answer"),
        "hasSDS_theorem_decls_in_row_modules": sum(sds_thms[m] for m in rows),
        "instances_with_lean": len(lean_rows), "instances_distinct_lean_names": len({r["lean"] for r in lean_rows}),
        "cases_with_attributed_bytes": len(per_case), "lean_cases_without_attributed_bytes": len(ids - set(per_case)),
        "cert_bytes_max": top_cases[0], "cert_bytes_median": statistics.median(sizes),
        "cert_bytes_p90": sizes[int(0.9 * len(sizes))], "cert_bytes_min": sizes[0],
        "cert_bytes_total": sum(sizes), "shared_bytes_in_row_modules": shared,
        "cert_top": [(k, v) for k, v in top_cases],
        "share_bytes_median": statistics.median(share_sizes), "share_bytes_p90": share_sizes[int(0.9 * len(share_sizes))],
        "share_top": [(k, round(v), sorted(m for m, ks in cases_of.items() if k in ks)[:4]) for k, v in top_share],
        "cases_of_top_modules": {m: sorted(cases_of.get(m, ()))[:20] for m, *_ in base_cov["top"][:6]},
        "nodes_max": max(nodes) if nodes else None,
        "logs_build_files": nlogs,
        "baseline_root": base_cov,
        "head_root": coverage(head_clo, best, last_change(HEAD)),
        "head_closure_minus_baseline": sorted(head_clo - clo), "baseline_closure_minus_head": len(clo - head_clo),
        "longest_single_case_modules": sorted(single, key=lambda x: -x[1])[:5],
        "peak_gb_top": sorted(peaks, reverse=True)[:8],
    }
    (HERE / "stats.json").write_text(json.dumps(out, indent=1, ensure_ascii=False), encoding="utf-8")
    print(json.dumps(out, indent=1, ensure_ascii=False))


if __name__ == "__main__":
    main()
