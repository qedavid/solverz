"""Run ind.exe on rows (id, key) with a time cap; append one line per row to the output as it finishes.
Usage: python run.py <rows.tsv> <out.tsv> <sec> <workers> [extra ind args...]"""
import sys, re, subprocess, concurrent.futures as cf, threading, os, time
IND = os.environ.get("IND_EXE", r"problems/signed-difference-sets/scratch/parallel/3-join/ind/ind3.exe")
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
src, dst, sec, workers = sys.argv[1], sys.argv[2], float(sys.argv[3]), int(sys.argv[4])
extra = sys.argv[5:]
rows = [l.split("\t")[:2] for l in open(src).read().splitlines()[1:] if l.strip()]
done = set()
if os.path.exists(dst):
    done = {l.split("\t")[0] for l in open(dst).read().splitlines()}
lock = threading.Lock()
def one(rid, key):
    v, k, lam, inv = KEY.fullmatch(key).groups()
    t0 = time.time()
    try:
        out = subprocess.run([IND, k, lam, inv, "--sec", str(sec)] + extra, capture_output=True, text=True,
                             timeout=sec * 1.5 + 30).stdout
        res = [l for l in out.splitlines() if l.startswith("RESULT")]
        res = res[0].split("\t")[1:] if res else ["error", "no result line", "", ""]
    except subprocess.TimeoutExpired:
        res = ["undecided", "wall timeout", f"{time.time() - t0:.1f}", ""]
    with lock:
        with open(dst, "a") as f: f.write("\t".join([rid, key] + res) + "\n")
    return rid
todo = [(r, k) for r, k in rows if r not in done]
with cf.ThreadPoolExecutor(workers) as ex:
    for _ in ex.map(lambda a: one(*a), todo): pass
print("finished", len(todo))
