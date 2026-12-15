"""Predictions of the extension and flat transfers from scan_*.json against instances.csv."""
import sys, json, csv, re, collections, os
sys.path.insert(0, os.path.dirname(__file__))
from grp import type_of_ms, factorint
from lr import has_sub
here = os.path.dirname(__file__)
scan = json.load(open(os.path.join(here, sys.argv[1])))
rows = list(csv.DictReader(open(os.path.join(here, '..', '..', 'instances.csv'), encoding='utf-8')))
P = collections.defaultdict(list)
for r in rows:
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]*)\]\)', r['key'])
    vkl = (int(m[1]), int(m[2]), int(m[3])); g = tuple(int(x) for x in m[4].split(',') if x)
    P[vkl].append((g, r['status'], r['id']))
def hosts(Ht, Nt, Qt):
    for p in set(Ht) | set(Nt) | set(Qt):
        if not has_sub(Ht.get(p, ()), tuple(Nt.get(p, ())), tuple(Qt.get(p, ()))): return False
    return True
def ptype(d): return {int(p): tuple(t) for p, t in d.items()}
def flat(w):
    c = collections.Counter(w)
    return len(c) == 1 or (len(c) == 2 and min(c.values()) == 1)
ext = collections.defaultdict(set); fl = collections.defaultdict(set); src = collections.defaultdict(set)
conflicts = []
for oid, o in scan.items():
    if not o.get('sds') or o.get('skipped'): continue
    vkl = tuple(o['vkl'])
    for h in o['hits']:
        Nt, Qt = ptype(h['Nt']), ptype(h['Qt'])
        nN = 1
        for p, t in Nt.items(): nN *= p ** sum(t)
        for g, st, nid in P.get(vkl, []):
            Ht = type_of_ms(g)
            if hosts(Ht, Nt, Qt):
                ext[nid].add(oid); src[nid].add((oid, h['N'], h['Q'], 'ext'))
            if flat(h['w']):
                # any H with a subgroup of type N (index fixed by the order)
                qn = vkl[0] // nN
                ok = False
                # some quotient type nu of order qn with c>0
                def parts(n, m=None):
                    if m is None: m = n
                    if n == 0: yield (); return
                    for i in range(min(n, m), 0, -1):
                        for r in parts(n - i, i): yield (i,) + r
                fq = factorint(qn)
                import itertools
                choices = [[(p, nu) for nu in parts(e)] for p, e in fq.items()]
                for combo in itertools.product(*choices):
                    if hosts(Ht, Nt, dict(combo)): ok = True; break
                if ok:
                    fl[nid].add(oid); src[nid].add((oid, h['N'], h['Q'], 'flat'))
status = {r['id']: r['status'] for r in rows}
key = {r['id']: r['key'] for r in rows}
for name, S in (('extension', ext), ('flat', fl)):
    c = collections.Counter(status[n] for n in S)
    print(name, dict(c))
    for n in sorted(S, key=lambda s: int(s[1:])):
        if status[n] == 'none': conflicts.append((name, n, key[n], sorted(S[n])))
    for n in sorted(S, key=lambda s: int(s[1:])):
        if status[n] == 'open': print('  OPEN', n, key[n], sorted(src[n])[:3])
print('conflicts', conflicts[:20], len(conflicts))
# exists rows explained (in a group other than the source object's)
expl = [n for n in set(ext) | set(fl) if status[n] == 'exists']
print('exists rows reached', len(expl))
json.dump({n: sorted(map(list, src[n])) for n in src}, open(os.path.join(here, 'pred_' + sys.argv[1]), 'w'))
