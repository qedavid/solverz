"""Chain per row: ind10 (join by columns, hybrid branching) with a cap; if undecided, ind10 --levels with a longer cap.
Appends: id, key, status, reason, seconds, info, method. Usage: python run2.py <rows.tsv> <out.tsv> <sec1> <sec2> <workers> [extra]"""
import sys, re, subprocess, concurrent.futures as cf, threading, os, time
IND = r"problems/signed-difference-sets/scratch/parallel/3-join/ind/ind12.exe"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
src, dst, sec1, sec2, workers = sys.argv[1], sys.argv[2], float(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
extra = sys.argv[6:]
rows = [l.split("\t")[:2] for l in open(src).read().splitlines()[1:] if l.strip()]
done = {l.split("\t")[0] for l in open(dst).read().splitlines()} if os.path.exists(dst) else set()
lock = threading.Lock()
def call(k, lam, inv, sec, more):
    t0 = time.time()
    try:
        out = subprocess.run([IND, k, lam, inv, "--sec", str(sec)] + extra + more, capture_output=True, text=True, timeout=sec * 1.3 + 60).stdout
        res = [l for l in out.splitlines() if l.startswith("RESULT")]
        return res[0].split("\t")[1:] if res else ["error", "no result line", f"{time.time() - t0:.1f}", ""]
    except subprocess.TimeoutExpired:
        return ["undecided", "wall timeout", f"{time.time() - t0:.1f}", ""]
def one(rid, key):
    v, k, lam, inv = KEY.fullmatch(key).groups()
    res = call(k, lam, inv, sec1, []); method = "columns"
    if res[0] not in ("none", "exists", "na") and "list" not in res[1]:
        r2 = call(k, lam, inv, sec2, ["--levels"])
        res = r2 + [f"first: {res[0]} ({res[1]})"]; method = "levels"
    with lock:
        with open(dst, "a") as f: f.write("\t".join([rid, key] + res[:4] + [method] + res[4:]) + "\n")
todo = [(r, k) for r, k in rows if r not in done]
with cf.ThreadPoolExecutor(workers) as ex:
    list(ex.map(lambda a: one(*a), todo))
print("finished", len(todo))
