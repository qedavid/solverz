"""E34 runner: xlists.py on each case of cases.tsv (or on validation keys), one at a time, and the comparison.

python run.py cases <cap s> [ids ...]   the 47 cases (not the 13 that R58's own join did not finish) -> out/cases.jsonl
python run.py keys <file> <cap s>        any keys (validation) -> out/<file stem>.jsonl
python run.py validate                  out/validate_keys.jsonl (+ val2.jsonl) against R53's ind12 -> validate.out
python run.py compare                   out/cases.jsonl against cases.tsv -> compare.tsv, compare.out

Guards (night rules, 2026-12-01): below-normal priority, a case starts only with >= 7 GB available RAM (its 1 GB cap + 6 GB) (else it waits),
the Python process is killed above 1 GB (verdict RAM); the time cap is xlists.py's own deadline (+30 s hard kill).
A later run of a case replaces an earlier one in the comparison (the last line counts).
"""
import csv
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "E26"))
import pool  # noqa: E402  (avail_mb, proc_mb)

OUT = os.path.join(HERE, "out")
CAP_MB, FREE_MB = 1024, 5120  # a case uses < 0.6 GB; cap + 4 GB available before it starts
BELOW_NORMAL = 0x4000


def run_one(key, cap):
    while pool.avail_mb() < FREE_MB:
        time.sleep(10)
    t0 = time.time()
    p = subprocess.Popen([sys.executable, os.path.join(HERE, "xlists.py"), key, str(cap)], stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, text=True, creationflags=BELOW_NORMAL)
    peak, verdict = 0, None
    while p.poll() is None:
        peak = max(peak, pool.proc_mb(p.pid))
        if peak > CAP_MB:
            verdict = "RAM"
        elif time.time() - t0 > cap + 30:
            verdict = "TIMEOUT"
        if verdict:
            subprocess.run(["taskkill", "/F", "/T", "/PID", str(p.pid)], capture_output=True)
            p.wait()
            return dict(key=key, status=verdict, sec=round(time.time() - t0, 1), peak_mb=peak)
        time.sleep(0.25)
    out, err = p.communicate()
    try:
        res = json.loads(out.strip().splitlines()[-1])
    except (ValueError, IndexError):
        res = dict(key=key, status="ERR", err=err.strip()[-300:])
    res["peak_mb"] = peak
    return res


def cases():
    rows = list(csv.DictReader(open(os.path.join(HERE, "cases.tsv"), encoding="utf-8"), delimiter="\t"))
    audit = {r["id"]: r["why"] for r in csv.DictReader(open(os.path.join(HERE, "..", "..", "papers", "P2", "data",
                                                                          "open", "e-audit.tsv"), encoding="utf-8"),
                                                       delimiter="\t")}
    return [r for r in rows if "was cut" not in audit[r["id"]]]


def main():
    os.makedirs(OUT, exist_ok=True)
    pool.low_priority()
    mode = sys.argv[1]
    if mode == "cases":
        cap = float(sys.argv[2])
        want = set(sys.argv[3:])
        todo = [(r["id"], r["key"]) for r in cases() if not want or r["id"] in want]
        path = os.path.join(OUT, "cases.jsonl")
    elif mode == "keys":
        src, cap = sys.argv[2], float(sys.argv[3])
        todo = [tuple(ln.split("\t")[:2]) for ln in open(src, encoding="utf-8").read().splitlines() if ln.strip()]
        path = os.path.join(OUT, os.path.splitext(os.path.basename(src))[0] + ".jsonl")
    elif mode == "validate":
        return validate()
    else:
        return compare()
    for rid, key in todo:
        res = run_one(key, cap)
        res["id"], res["cap"] = rid, cap
        with open(path, "a", encoding="utf-8") as f:
            f.write(json.dumps(res) + "\n")
        print(rid, res.get("status"), res.get("contr"), res.get("orders"), res.get("sec"), flush=True)


def validate():
    """validate_keys.tsv (R53's exact engine ind12: contraction count, list size per order) against xlists.py's runs
    (out/validate_keys.jsonl, then out/val2.jsonl: the rows re-run after the spectral fallback was added)."""
    ref = {}
    for ln in open(os.path.join(HERE, "validate_keys.tsv"), encoding="utf-8"):
        rid, key, contr, lists, status, src = ln.rstrip("\n").split("\t")
        ref[rid] = (key, int(contr), json.loads(lists), status, src)
    got = {}
    for name in ("validate_keys.jsonl", "val2.jsonl"):
        p = os.path.join(OUT, name)
        if os.path.exists(p):
            for ln in open(p, encoding="utf-8"):
                r = json.loads(ln)
                got[r["id"]] = r
    lines, n_eq = ["id\tkey\tstatus\tind12 contr\tE34 contr\tind12 lists\tE34 lists\tverdict"], 0
    for rid, (key, c, li, st, src) in ref.items():
        g = got.get(rid, {})
        eq = g.get("contr") == c and all(g.get("orders", {}).get(u) == s for u, s in li.items())
        n_eq += eq
        lines.append(f"{rid}\t{key}\t{st}\t{c}\t{g.get('contr')}\t{json.dumps(li)}\t{json.dumps(g.get('orders'))}\t"
                     f"{'EQUAL' if eq else 'DIFFER or undecided'}")
    lines.append(f"# {n_eq} of {len(ref)} rows: contraction count and every list size equal to ind12's")
    open(os.path.join(HERE, "validate.out"), "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")
    print(lines[-1])


def compare():
    ref = {r["id"]: r for r in cases()}
    got = {}
    for ln in open(os.path.join(OUT, "cases.jsonl"), encoding="utf-8"):
        r = json.loads(ln)
        got[r["id"]] = r
    lines = ["id\tkey\tsource\trecord contr\texact contr\trecord lists\texact lists\tverdict\tsec"]
    tally = {}
    for rid, r in ref.items():
        g = got.get(rid)
        rl = json.loads(r["lists"]) if r["lists"] not in ("-", "") else {}
        rc = int(r["contr"]) if r["contr"] not in ("-", "None") else None
        if g is None:
            verdict = "not run"
        elif g.get("status") not in ("complete", "empty list", "partial") or "contr" not in g:
            verdict = f"undecided ({g.get('status')}: {g.get('where', '')})"
        elif any(g["orders"].get(str(u)) in (None, "cut", "notexact") for u in rl):
            verdict = f"undecided (a list the record has: {g.get('where', '')})"
        else:
            gl = g["orders"]
            same_c = rc == g["contr"]
            # every order the record has must be equal; an order the record lacks counts only if it is empty here
            same_l = all(str(u) in gl and gl[str(u)] == s for u, s in rl.items())
            extra_empty = [u for u, s in gl.items() if u not in rl and s == 0]
            if same_c and same_l:
                verdict = "EQUAL"
            elif same_c and extra_empty and all(gl.get(u) == s for u, s in rl.items() if u in gl):
                verdict = "EQUAL (an order the record lacks is empty)"
            else:
                verdict = "DIFFER"
        tally[verdict.split(" (")[0]] = tally.get(verdict.split(" (")[0], 0) + 1
        lines.append(f"{rid}\t{r['key']}\t{r['source']}\t{rc}\t{g.get('contr') if g else '-'}\t{json.dumps(rl)}\t"
                     f"{json.dumps(g.get('orders')) if g else '-'}\t{verdict}\t{g.get('sec') if g else '-'}")
    open(os.path.join(HERE, "compare.tsv"), "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")
    rep = f"{len(ref)} cases: " + ", ".join(f"{k} {v}" for k, v in sorted(tally.items()))
    open(os.path.join(HERE, "compare.out"), "w", encoding="utf-8", newline="\n").write(rep + "\n")
    print(rep)


if __name__ == "__main__":
    main()
