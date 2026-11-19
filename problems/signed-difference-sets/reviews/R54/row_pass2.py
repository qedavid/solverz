# row_pass2.py sec: second pass over the rows my search cut at 90 s: both class orders (by character order, and the
# greedy subgroup order), `sec` each. Decided rows go to row_pass2.tsv (merged into checked.tsv at the end, when nothing else appends).
import sys, os, time, json
import xrow
sec = float(sys.argv[1])
TAB, NL = chr(9), chr(10)
OUT = 'checked.tsv'
todo = []
for l in open(OUT, encoding='utf-8'):
    p = l.rstrip(NL).split(TAB)
    if p[0] == 'row' and p[5].startswith('not decided') and 'cut: time' in p[4]: todo.append(p)
# smallest groups first
todo.sort(key=lambda p: int(p[2].split('(')[1].split(',')[0]))
xrow.LIST_SEC = 400
for p in todo:
    key = p[2].split(';')[0]
    inv, k, lam = xrow.parse_key(key)
    best = None
    for reorder in (False, True):
        t0 = time.time()
        try: res = xrow.decide(inv, k, lam, sec, reorder=reorder, prune=True)
        except xrow.Cut as e: res = dict(status='cut', reason=str(e))
        res['wall2'] = time.time() - t0; res['reorder'] = reorder
        if res['status'] in ('none', 'set'): best = res; break
    if best is None: continue
    mine = best['status'] + (': ' + best.get('reason', '') if best['status'] == 'none' else ': ' + best.get('set', ''))
    verdict = 'EQUAL' if best['status'] == 'none' else 'DIFFERENT'
    how = 'xrow.decide, second pass with list pruning through subgroups (%s class order, cap %d s): %s; list sizes %s -> %s, subgroups %s, nodes %s' % ('greedy subgroup' if best['reorder'] else 'by character order', sec, best.get('reason', ''), best.get('sizes_before_pruning'), best.get('sizes'), best.get('subgroups'), best.get('nodes'))
    new = TAB.join(['row', p[1], p[2], 'none', mine, verdict, how, '%.1f' % best['wall2']])
    with open('row_pass2.tsv', 'a', encoding='utf-8') as f: f.write(new + NL)      # merged into checked.tsv at the end
    print(p[1], key, best['status'], best.get('nodes'), round(best['wall2'], 1), flush=True)
