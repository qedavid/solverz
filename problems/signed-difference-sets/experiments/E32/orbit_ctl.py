"""Brief 5 control (completeness at large r): for rows with a known set and gcd(v, n) = 1, take one set the engine
found, build its whole orbit under x -> t x + g (t a unit of exp(G), g in G), keep the M-fixed members, and require
every one of them in the engine's complete list (no symmetry cut, no solution cap).
Usage: python orbit_ctl.py <out.tsv> <procs> <secs> [min_r]"""
import sys, os, math, itertools, subprocess
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen5
from run5 import instances, EXE

def one(args):
    rid, row, secs = args
    D = gen5.build(row['v'], row['k'], row['lam'], row['f'], 'orbit')
    if D is None or D == 'DEAD' or D['box'] != 1: return None
    path = os.path.join(HERE, "rel", f"oc_{rid}_{os.getpid()}.txt")
    gen5.write(path, D)
    p = subprocess.run([EXE, path, "2000", "1e12", str(secs), "0", "1000000000"], capture_output=True, text=True)
    os.remove(path)
    res = [l for l in p.stdout.splitlines() if l.startswith("RESULT")]
    st = res[0].split()[1] if res else 'NORESULT'
    mine = {tuple(int(x) for x in l.split()[1:]) for l in p.stdout.splitlines() if l.startswith("SOL")}
    head = f"{rid}\t({row['v']},{row['k']},{row['lam']}) {row['f']}\tr={D['r']} primes={D['used']}"
    if 'why=time' in res[0] or 'why=final_cap' in res[0]: return f"{head}\tCUT\t{st} sols={len(mine)}"
    if not mine: return f"{head}\tNOSET\t{st}"
    fg = D['fg']; E = math.lcm(*fg); els = list(itertools.product(*[range(a) for a in fg])); idx = {x: i for i, x in enumerate(els)}
    cells = D['cells']; cell_of = D['cell_of']
    b0 = next(iter(mine)); d0 = {x: b0[cell_of[i]] for i, x in enumerate(els)}
    units = [t for t in range(1, E + 1) if math.gcd(t, E) == 1]
    fixed = set()
    for t in units:
        img = {tuple(t * xi % a for xi, a in zip(x, fg)): val for x, val in d0.items() if val}
        for g in els:
            sh = {tuple((xi + gi) % a for xi, gi, a in zip(x, g, fg)): val for x, val in img.items()}
            # M-fixed: constant on every cell
            b = []
            ok = True
            for cell in cells:
                vals = {sh.get(x, 0) for x in cell}
                if len(vals) != 1: ok = False; break
                b.append(vals.pop())
            if ok: fixed.add(tuple(b))
    missing = fixed - mine
    verdict = 'COMPLETE' if not missing else 'MISSING'
    return f"{head}\t{verdict}\tengine={st} listed={len(mine)} orbit_fixed={len(fixed)} missing={len(missing)} extra_classes={'yes' if mine - fixed else 'no'}"

if __name__ == "__main__":
    out, procs, secs = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    min_r = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    inst = instances(); tasks = []
    for l in open(os.path.join(HERE, 'ctl_exists.tsv'), encoding='utf-8'):
        t = l.split('\t')
        if t[4] != 'FOUND': continue
        r = int(t[5].split()[0].split('=')[1])
        if r >= min_r and inst[t[0]]['v'] <= 260: tasks.append((t[0], inst[t[0]], secs))
    tasks.append(('N2996', inst['N2996'], secs))
    with Pool(procs) as pool, open(out, 'a', encoding='utf-8') as fo:
        for line in pool.imap_unordered(one, tasks):
            if line: fo.write(line + '\n'); fo.flush()
