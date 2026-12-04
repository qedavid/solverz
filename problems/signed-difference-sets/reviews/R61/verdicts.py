# Per-row table: O3 route, MILP status, my exact quotient check (rows_out.tsv), C43 origin (origin_all.txt), DFS-row runs.
import re, os
milp = dict(l.split()[:2] for l in open('milp_status.txt'))
src = {l.split()[0]: (l.split()[1], ' '.join(l.split()[2:])) for l in open('rows_src.txt')}
mine = {}
for l in open('rows_out.tsv'):
    a = l.rstrip('\n').split('\t'); mine[a[0]] = '%s %s %s' % (a[3], a[2], a[4].split()[0])
orig = {l.split()[0] for l in open('origin_all.txt') if 'KILL' in l}
extra = {}
for f in ('dfs_rows.out', 'n22058_long.out', 'n22058_iv.out', 'n44979_q.out'):
    if os.path.exists(f):
        for l in open(f):
            m = re.match(r'RESULT (N\d+) \S+ (Q=\S+) (\S+) (nodes=\d+)', l)
            if m: extra.setdefault(m[1], []).append('%s %s %s' % (m[3], m[2], m[4]))
            m = re.match(r'(N\d+) \S+ (\[[\d, ]+\]) (\S+) (nodes=\d+)', l)
            if m: extra.setdefault(m[1], []).append('%s Q=%s %s' % (m[3], m[2].replace(' ', ''), m[4]))
cnt = {}
with open('verdicts.tsv', 'w') as f:
    f.write('id\tkey\tO3 route\tMILP\tindependent (this review)\tverdict\n')
    for i, (key, route) in src.items():
        ind = []
        if i in mine: ind.append('qimg ' + mine[i])
        if i in orig: ind.append('C43 origin kill (origin_all.txt)')
        ind += ['qimg ' + x for x in extra.get(i, [])]
        conf = any(x.startswith('qimg NO-IMAGE') for x in ind) or i in orig
        img = any('qimg IMAGE' in x for x in ind)
        v = 'REFUTED' if img else ('confirmed' if conf else 'unconfirmed')
        cnt[v] = cnt.get(v, 0) + 1
        f.write('\t'.join([i, key, route, milp.get(i, '?'), '; '.join(ind) or '-', v]) + '\n')
print(cnt)
