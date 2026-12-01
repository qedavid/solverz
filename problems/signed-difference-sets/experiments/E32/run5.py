"""Brief 5 driver: gen5.py + Lat5 on rows. Usage:
  python run5.py <out.tsv> <tasks file: 'id mode [label]' per line> <procs> <est_cap> <secs> [sym=1] [maxsol=20] [maxd=130]
One single-threaded Lat5 per row. Found vectors are re-tested exactly in Python (gen5.check_exact)."""
import sys, os, csv, re, subprocess, time
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
EXE = os.environ.get("LAT5", os.path.join(HERE, "Lat5", "bin", "Lat5.exe"))
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")

def instances():
    out = {}
    with open(WT + "/instances.csv", newline='', encoding='utf-8') as fh:
        for row in csv.DictReader(fh):
            m = KEY.match(row['key'])
            out[row['id']] = dict(v=int(m[1]), k=int(m[2]), lam=int(m[3]), f=[int(x) for x in m[4].split(',')], status=row['status'])
    return out

def one(args):
    rid, row, mode, label, est, secs, sym, maxsol, maxd = args
    sys.path.insert(0, HERE)
    import gen5
    t0 = time.time()
    head = f"{rid}\t{mode}\t{label}\t({row['v']},{row['k']},{row['lam']}) {row['f']}"
    try:
        D = gen5.build(row['v'], row['k'], row['lam'], row['f'], mode, maxd=maxd)
    except Exception as ex:
        return f"{head}\tGENERROR\t{type(ex).__name__} {ex}"
    if D is None: return f"{head}\tSKIP\tno usable prime"
    if D == 'DEAD': return f"{head}\tDEAD\ta self-inverse class with an odd exponent"
    path = os.path.join(HERE, "rel", f"{rid}_{mode}_{os.getpid()}.txt")
    gen5.write(path, D)
    tg = time.time() - t0
    try:
        p = subprocess.run([EXE, path, str(est), "1e12", str(secs), str(sym), str(maxsol)], capture_output=True, text=True, timeout=secs * 2 + 600)
    except subprocess.TimeoutExpired:
        os.remove(path); return f"{head}\tTIMEOUT\t"
    os.remove(path)
    res = [l for l in p.stdout.splitlines() if l.startswith("RESULT")]
    if not res: return f"{head}\tNORESULT\trc={p.returncode} {p.stderr.strip()[:200]}"
    kv = dict(t.split('=', 1) for t in res[0].split()[1:] if '=' in t)
    sols = [[int(x) for x in l.split()[1:]] for l in p.stdout.splitlines() if l.startswith("SOL")]
    ok = sum(1 for b in sols if gen5.check_exact(D, b)) if D['size'] <= 600 else -1
    first = ' '.join(map(str, sols[0])) if sols else ''
    info = (f"r={kv['r']} box={D['box']} primes={D['used']} skipped={D['skipped']} items={kv['items']} branch={D['nbranch']} closed={kv['closed']} "
            f"enum={kv['closed_nodes']} total={kv['total_nodes']} leafpts={kv['leafpts']} boxpts={kv['boxpts']} abscut={kv['abscut']} sols={kv['sols']} exact_ok={ok} "
            f"minDq={kv['minDq']} why={kv['why']} gen={tg:.1f}s run={kv['secs']}s")
    return f"{head}\t{kv['status']}\t{info}\t{first}"

if __name__ == "__main__":
    out, tasks_file, procs, est, secs = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5])
    sym = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    maxsol = int(sys.argv[7]) if len(sys.argv) > 7 else 20
    maxd = int(sys.argv[8]) if len(sys.argv) > 8 else 130
    inst = instances()
    os.makedirs(os.path.join(HERE, "rel"), exist_ok=True)
    done = set()
    if os.path.exists(out): done = {tuple(l.split('\t')[:2]) for l in open(out, encoding='utf-8')}
    tasks = []
    for l in open(tasks_file, encoding='utf-8'):
        t = l.split()
        if not t or (t[0], t[1]) in done: continue
        tasks.append((t[0], inst[t[0]], t[1], t[2] if len(t) > 2 else '-', est, secs, sym, maxsol, maxd))
    with Pool(procs) as pool, open(out, 'a', encoding='utf-8') as fo:
        for line in pool.imap_unordered(one, tasks):
            fo.write(line + '\n'); fo.flush()
