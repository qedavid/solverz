"""H94: the 16 rows (parameters against instances.csv, structure, my rule verdicts) and the table controls."""
import sys, collections, time
import core

ROWS = 'N38249 N45732 N45747 N41269 N41270 N41272 N41273 N41276 N11457 N11459 N19345 N67177 N67178 N67179 N67180 N67182'.split()
H94KEYS = {}
for l in open(r'problems/signed-difference-sets/scratch/handover/rows/H94.tsv', encoding='utf-8'):
    a = l.rstrip('\n').split('\t')
    if a[0].startswith('N'): H94KEYS[a[0]] = a[1]
inst = core.load_instances()

def verdicts(r, cap):
    return dict(M1=core.M1_kill(r), B=core.B_pigeon_kill(r), Z2=core.Z2_kill(r, cap))

if sys.argv[1] == 'rows':
    for i in ROWS:
        row = inst[i]; key = row['key']
        assert H94KEYS[i] == key, (i, key, H94KEYS[i])
        v, k, lam, fac = core.parse_key(key)
        r = core.Row(v, k, lam, fac)
        mu = r.v - 2 * r.s + r.lam
        print(i, key, row['status'], row['evidence'][:40], '| m=%d s=%d rigid=%s U=%s V=%s taus=%s mu=%d' % (r.m, r.s, r.rigid, r.Uq, r.Vq, r.taus, mu))
        for name, why in verdicts(r, 3000000).items():
            if why: print('   ', name, 'KILL:', why)
elif sys.argv[1] == 'control':
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 300000
    cnt = collections.Counter(); t0 = time.time()
    for i, row in inst.items():
        v, k, lam, fac = core.parse_key(row['key'])
        if v > 520: continue
        r = core.Row(v, k, lam, fac)
        if not r.H: continue
        for name, why in verdicts(r, cap).items():
            cnt[(row['status'], name, 'kill' if why else 'pass')] += 1
            if why and row['status'] == 'exists': print('CONFLICT', i, row['key'], name, why, flush=True)
            if why and row['status'] == 'open': print('OPENKILL', i, row['key'], name, why[:150], flush=True)
    for x in sorted(cnt.items()): print(x)
    print('time', round(time.time() - t0))
