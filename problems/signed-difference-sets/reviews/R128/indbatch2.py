"""ind12 --listsonly on the E34 cases (compare.tsv), below-normal priority, a time cap each, RAM watch (kill > 2.5 GB)."""
import csv, json, re, subprocess, sys, time
sys.path.insert(0, "../../experiments/E26"); import pool
CMP = "../../experiments/E34/compare.tsv"
cap = float(sys.argv[1]); out = sys.argv[2]; only = set(sys.argv[3:])
rows = list(csv.DictReader(open(CMP, encoding="utf-8"), delimiter="\t"))
for r in rows:
    if only and r["id"] not in only: continue
    m = re.match(r"SDS\((\d+),(\d+),(\d+),\[([\d,]+)\]\)", r["key"])
    v, k, lam, inv = m.groups()
    while pool.avail_mb() < 5500: time.sleep(10)
    t0 = time.time()
    p = subprocess.Popen(["./ind.exe", k, lam, inv, "--listsonly", "--listsec", str(cap)], stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, text=True, creationflags=0x4000)
    peak = 0; res = None
    while p.poll() is None:
        try: peak = max(peak, pool.proc_mb(p.pid))
        except Exception: pass
        if peak > 2500 or pool.avail_mb() < 4000 or time.time() - t0 > cap * 3 + 60:
            p.kill(); res = f"KILLED peak={peak}"; break
        time.sleep(0.5)
    o, e = p.communicate()
    if res and res.startswith("KILLED"): res += f" avail={pool.avail_mb()}"
    if res is None:
        line = [l for l in o.splitlines() if l.startswith("RESULT")]
        res = line[-1] if line else ("NOOUT " + e[-200:].replace("\n", " "))
    with open(out, "a", encoding="utf-8") as f:
        f.write(f"{r['id']}\t{r['key']}\t{r['verdict'][:9]}\trec={r['record contr']}/{r['record lists']}\tE34={r['exact contr']}/{r['exact lists']}\t{time.time()-t0:.1f}s\tpeak={peak}MB\t{res}\n")
