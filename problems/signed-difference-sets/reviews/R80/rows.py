"""Open G2 rows with parameters (own loader)."""
import csv, json, math, os
BASE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..')
def order(a, w):
    if w == 1: return 1
    x, j = a % w, 1
    while x != 1: x = x * a % w; j += 1
    return j
def sc(q, w):
    if w <= 2: return True
    return any(pow(q, j, w) == w - 1 for j in range(1, order(q, w) + 1))
def load():
    st = {}
    with open(os.path.join(BASE, 'instances.csv'), newline='', encoding='utf-8') as f:
        for r in csv.reader(f): st[r[0]] = r[3]
    out = []
    with open(os.path.join(BASE, 'scratch/w19/fam/families.tsv'), newline='', encoding='utf-8') as f:
        for r in csv.DictReader(f, delimiter='\t'):
            if r['family'] != 'G2' or st.get(r['id']) != 'open': continue
            v, k, lam = int(r['v']), int(r['k']), int(r['lam']); grp = json.loads(r['group'])
            U = sorted(g & -g for g in grp if g & -g > 1); V = sorted(g // (g & -g) for g in grp if g // (g & -g) > 1)
            n = k - lam; m = math.isqrt(n // 4); assert 4 * m * m == n
            p = min(d for d in range(3, m + 1) if m % d == 0)
            s = math.isqrt(k + lam * (v - 1)); assert s * s == k + lam * (v - 1)
            w = 1
            for d in V: w = w * d // math.gcd(w, d)
            f_ = order(p, w); eU = max(U)
            out.append(dict(id=r['id'], v=v, k=k, lam=lam, U=U, V=V, m=m, p=p, s=s, w=w, f=f_, eU=eU, oU=math.prod(U),
                            oV=math.prod(V) if V else 1, sc2=sc(2, w), t=pow(p, f_, eU)))
    return out
if __name__ == '__main__':
    R = load(); print(len(R), 'rows;', sum(r['sc2'] for r in R), '2-sc;', sum(r['f'] % 2 for r in R), 'f odd;',
                      sum(r['t'] != 1 for r in R), 't nontrivial on U;', sum(r['sc2'] and r['t'] != 1 for r in R), 'of them 2-sc')
