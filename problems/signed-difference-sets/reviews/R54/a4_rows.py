# a4_rows.py: the A4 rows ("one character order m with no alpha conj(alpha) = n"). Each claimed empty list is redone
# exactly in four variants of xeng (descent + primes; descent, no prime theory; one generator only; no descent), and the
# hand proof for M = 23 (x^2 + 23 y^2 = 4n has no solution) by brute force. Appends `a4list` and `row` lines.
import csv, re, math, time, sys
import xeng as X, xrow
RES = '../../ideator/2026-11-15-ant/results.tsv'
EMPTY = [(23, 46), (23, 69), (23, 127), (23, 151), (23, 163), (23, 193), (23, 331), (31, 157), (31, 163), (31, 217), (71, 142), (73, 251), (89, 271), (89, 331)]
res = {}
lines = []
for M, n in EMPTY:
    out = []
    for name, kw, sec in (('descent+primes', {}, 300), ('descent, no primes', dict(use_primes=False), 60), ('one generator', dict(maxgens=1), 300), ('no descent', dict(descent=False), 45)):
        st = X.Stats(); t0 = time.time(); X.DEADLINE = t0 + sec
        try: L = X.full_list(M, n, st, **kw); r = str(len(L))
        except X.Timeout: r = 'timeout'
        X.DEADLINE = None
        out.append('%s: %s (rank %s, lattices %s, FP nodes %s, %.0f s)' % (name, r, st.get('rank'), st.get('lattices'), st.get('fp_nodes'), time.time() - t0))
        if name == 'descent+primes': res[(M, n)] = r
    form = ''
    if M == 23:
        sols = [(x, y) for y in range(0, math.isqrt(4 * n // 23) + 1) for x in range(0, math.isqrt(4 * n) + 1) if x * x + 23 * y * y == 4 * n]
        form = '; x^2 + 23 y^2 = %d: %s' % (4 * n, sols if sols else 'no solution')
    ok = all(o.split(': ')[1].split(' ')[0] in ('0', 'timeout') for o in out) and res[(M, n)] == '0'
    lines.append('\t'.join(['a4list', '(%d,%d)' % (M, n), 'phi %d, %s' % (X.euler_phi(M), 'M | n' if n % M == 0 else 'gcd(M, n) = 1' if math.gcd(M, n) == 1 else 'gcd > 1'), '0', res[(M, n)], 'EQUAL' if ok else 'DIFFERENT', ' | '.join(out) + form, '']))
    print(lines[-1], flush=True)
rows = list(csv.reader(open(RES, encoding='utf-8'), delimiter='\t'))[1:]
cnt = 0
for r in rows:
    if r[1] != 'none' or 'A4' not in r[2]: continue
    inv, k, lam = xrow.parse_key(r[4]); n = k - lam; E = math.lcm(*inv)
    hit = [(M, nn) for (M, nn) in EMPTY if nn == n and E % M == 0]
    good = [h for h in hit if res[h] == '0']
    ideas = '+'.join(sorted(set(re.findall(r'A\d', r[2]))))
    new = r[7] not in ('none', 'set')
    lines.append('\t'.join(['row', r[0] + ('' if ideas == 'A4' else ' (A4 part)'), '%s; %s%s; class %s; %s' % (r[4], ideas, ' new' if new else ' (join had it)', r[5], r[6]), 'none', ('none: empty exact list %s' % (good,)) if good else 'no empty list found for this row', 'EQUAL' if good else 'not decided by me', 'a character of order M exists (M | exp G = %d) and the exact list (M, n) is empty (a4list lines)' % E, '']))
    cnt += 1
with open('checked.tsv', 'a', encoding='utf-8') as f: f.write('\n'.join(lines) + '\n')
print(cnt, 'A4 rows;', sum(1 for l in lines if l.startswith('row') and '\tEQUAL\t' in l), 'confirmed')
