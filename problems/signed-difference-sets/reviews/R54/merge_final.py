# merge_final.py: run when nothing else appends to checked.tsv. Merges row_pass2.tsv (rows decided in the second pass
# replace their "not decided" line), drops duplicate lines of the same kind and id (keeps a decided one), sorts by kind.
import os
TAB, NL = chr(9), chr(10)
L = [l for l in open('checked.tsv', encoding='utf-8').read().split(NL) if l.strip()]
head, body = L[0], [l.split(TAB) for l in L[1:]]
if os.path.exists('row_pass2.tsv'):
    body += [l.split(TAB) for l in open('row_pass2.tsv', encoding='utf-8').read().split(NL) if l.strip()]
best = {}
order = []
def rank(p):
    v = p[5] if len(p) > 5 else ''
    return 0 if 'DIFFERENT' in v else 1 if v.startswith('EQUAL') else 2
for p in body:
    key = (p[0], p[1])
    if key not in best: best[key] = p; order.append(key)
    elif rank(p) < rank(best[key]): best[key] = p
kinds = ['set', 'list', 'spot', 'latmin', 'variant', 'a4list', 'a1row', 'row']
out = [head]
for k in kinds:
    out += [TAB.join(best[key]) for key in order if key[0] == k]
out += [TAB.join(best[key]) for key in order if key[0] not in kinds]
open('checked.tsv', 'w', encoding='utf-8').write(NL.join(out) + NL)
print(len(body), 'lines in,', len(out) - 1, 'lines out')
