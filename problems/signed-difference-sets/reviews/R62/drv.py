"""H95 refuter driver: own row parameters (no code shared with F3) and calls to the Rust engine towerdfs.
python drv.py search OUT.jsonl CAP ID...      exhaustive search per (row, tau)
python drv.py checkset OUT.jsonl             every known rigid set must be accepted by the engine's checks"""
import sys, os, re, csv, json, math, glob, subprocess, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
P = os.path.normpath(os.path.join(HERE, '..', '..', '..', '..'))          # problem folder (main)
WT = os.path.normpath(os.path.join(P, '..', '..', '.worktrees', 'signed-difference-sets', 'problems', 'signed-difference-sets'))
EXE = os.environ.get('TDFS', os.path.join(HERE, 'towerdfs', 'target', 'release', 'towerdfs.exe'))
KEY = re.compile(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)')

def primes(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def selfconj(p, w):
    while w % p == 0: w //= p
    if w <= 2: return True
    x, seen = p % w, set()
    while x not in seen:
        if x == w - 1: return True
        seen.add(x); x = x * p % w
    return False

def params(v, k, lam, fac):
    n = k - lam; m = math.isqrt(n)
    if m * m != n or m < 2: return None
    s2 = k + lam * (v - 1); s = math.isqrt(s2)
    if s2 < 0 or s * s != s2: return None
    pm = primes(m); pu = [p for p in pm if v % p == 0]
    aU, aV = [], []
    for a in fac:
        u = 1
        for p in pu:
            while a % p == 0: a //= p; u *= p
        aU.append(u); aV.append(a)
    oU, oV = math.prod(aU), math.prod(aV)
    expG = math.lcm(*fac)
    if oU == 1 or oV == 1 or not all(selfconj(p, expG) for p in pm): return None
    taus = [((s - d * m) // oV, d) for d in (1, -1) if (s - d * m) % oV == 0]
    return dict(m=m, s=s, aU=aU, aV=aV, oU=oU, oV=oV, taus=taus)

def table():
    out = {}
    for r in csv.DictReader(open(os.path.join(WT, 'instances.csv'), encoding='utf-8')):
        g = KEY.match(r['key'])
        out[r['id']] = (r['status'], int(g[1]), int(g[2]), int(g[3]), [int(x) for x in g[4].split(',')])
    return out

def run(mode, pr, v, k, lam, fac, tau, d, extra):
    args = [EXE, mode, ','.join(map(str, pr['aU'])), ','.join(map(str, pr['aV'])), ','.join(map(str, fac)), str(pr['oV']),
            str(pr['m']), str(tau + d * pr['m']), str(tau), str(v), str(k), str(lam)] + extra
    r = subprocess.run(args, capture_output=True, text=True)
    return (r.stdout.strip() or 'ERR ' + r.stderr.strip()[-300:])

def known_sets():
    """id -> (v,k,lam,fac,string) from every round's sets.tsv; objects/ -> ('O..', ...)."""
    out = {}
    for p in glob.glob(os.path.join(P, 'scratch', 'ideator', '**', 'sets.tsv'), recursive=True):
        for l in open(p, encoding='utf-8'):
            a = l.rstrip('\n').split('\t')
            if len(a) >= 3 and a[0].startswith('N') and KEY.match(a[1]) and a[2] and set(a[2]) <= set('+-0'):
                g = KEY.match(a[1]); out.setdefault(a[0], (int(g[1]), int(g[2]), int(g[3]), [int(x) for x in g[4].split(',')], a[2]))
    for p in glob.glob(os.path.join(P, 'objects', 'O*.txt')):
        L = open(p, encoding='utf-8').read().split('\n')
        h = re.match(r'(\S+) \((\d+),(\d+),(-?\d+)\)', L[0])
        if not h: continue
        fac = [int(str(x).lstrip('C')) for x in h[1].replace('C', '').split('x')]
        D = {}
        for l in L[1:]:
            a = l.split()
            if len(a) == len(fac) + 1: D[tuple(int(x) for x in a[:-1])] = a[-1]
        st = ''.join(D.get(x, '0') for x in itertools.product(*[range(q) for q in fac]))
        out[os.path.basename(p)[:-4]] = (int(h[2]), int(h[3]), int(h[4]), fac, st)
    return out

if __name__ == '__main__':
    mode, outf = sys.argv[1], sys.argv[2]
    done = set()
    if os.path.exists(outf):
        for l in open(outf, encoding='utf-8'): done.add(json.loads(l)['id'])
    if mode == 'search':
        cap = sys.argv[3]; T = table()
        for id_ in sys.argv[4:]:
            if id_ in done: continue
            st, v, k, lam, fac = T[id_]; pr = params(v, k, lam, fac)
            res = dict(id=id_, key=f'SDS({v},{k},{lam},{fac})', table=st)
            if pr is None: res['out'] = 'not rigid'
            else:
                res['taus'] = pr['taus']; res['runs'] = [(tau, d, run('search', pr, v, k, lam, fac, tau, d, [cap])) for tau, d in pr['taus']]
            open(outf, 'a', encoding='utf-8').write(json.dumps(res) + '\n'); print(json.dumps(res)[:300], flush=True)
    elif mode == 'checkset':
        S = known_sets()
        for id_, (v, k, lam, fac, s) in sorted(S.items()):
            if id_ in done: continue
            pr = params(v, k, lam, fac)
            if pr is None or pr['oU'] > 256 or len(s) != v: continue
            tot = sum(1 if c == '+' else -1 if c == '-' else 0 for c in s)
            outs = [(tau, d, run('check', pr, v, k, lam, fac, tau, d, [s])) for tau, d in pr['taus']]
            res = dict(id=id_, key=f'SDS({v},{k},{lam},{fac})', sum=tot, aU=pr['aU'], runs=outs)
            open(outf, 'a', encoding='utf-8').write(json.dumps(res) + '\n'); print(json.dumps(res)[:300], flush=True)
