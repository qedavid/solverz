# row_batch.py part parts sec [group ...]: independent decision of the round's `none` rows with xrow.decide (exact lists
# from xeng). Appends `row` lines to checked.tsv; resumable. Order: round-robin over the idea groups, small v first.
import sys, os, csv, re, math, time, json, collections
import xrow
part, parts, sec = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
only = set(sys.argv[4:])
RES = '../../ideator/2026-11-15-ant/results.tsv'
rows = list(csv.reader(open(RES, encoding='utf-8'), delimiter='\t'))[1:]
groups = collections.defaultdict(list)
for r in rows:
    if r[1] != 'none': continue
    ideas = '+'.join(sorted(set(re.findall(r'A\d', r[2]))))
    new = r[7] not in ('none', 'set')
    if ideas == 'A4': continue                                  # decided list by list (a4_rows.py)
    g = ideas + (' new' if new else ' (join had it)')
    inv, k, lam = xrow.parse_key(r[4])
    groups[g].append((math.prod(inv), int(r[0][1:]), r[0], r[4], g, r[5], r[6]))
for g in groups: groups[g].sort()
A1STEP = int(os.environ.get('A1STEP', '1'))            # sample of the A1-only rows: every A1STEP-th by v
for g in list(groups):
    if g.startswith('A1 '): groups[g] = groups[g][::A1STEP]
order = []
i = 0
while any(groups.values()):
    for g in sorted(groups):
        if groups[g]: order.append(groups[g].pop(0))
order = [o for i, o in enumerate(order) if i % parts == part and (not only or o[4].split(' ')[0] in only)]
OUT = 'checked.tsv'
def done():
    s = set()
    if os.path.exists(OUT):
        for l in open(OUT, encoding='utf-8'):
            p = l.split('\t')
            if p[0] == 'row': s.add(p[1])
    return s
xrow.LIST_SEC = max(sec, 150)
for v, _, rid, key, g, cls, dom in order:
    if rid in done(): continue
    inv, k, lam = xrow.parse_key(key); t0 = time.time()
    try: res = xrow.decide(inv, k, lam, sec, prune=True)
    except xrow.Cut as e: res = dict(status='cut', reason=str(e))
    except Exception as e: res = dict(status='error', reason=repr(e)[:200])
    wall = time.time() - t0
    mine = res['status'] + ((': ' + res.get('reason', '')) if res['status'] != 'set' else ': ' + res.get('set', ''))
    verdict = 'EQUAL' if res['status'] == 'none' else ('DIFFERENT' if res['status'] == 'set' else 'not decided by me')
    how = 'xrow.decide (exact lists, pruning through subgroups, own search): list sizes %s -> %s, subgroups %s, nodes %s' % (res.get('sizes_before_pruning'), res.get('sizes'), res.get('subgroups'), res.get('nodes'))
    line = '\t'.join(['row', rid, '%s; %s; class %s; %s' % (key, g, cls, dom), 'none', mine, verdict, how, '%.1f' % wall]) + '\n'
    with open(OUT, 'a', encoding='utf-8') as f: f.write(line)
    for kk in list(xrow.LIST_CACHE):
        if xrow.LIST_CACHE[kk].size > 2_000_000: del xrow.LIST_CACHE[kk]
