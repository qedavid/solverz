"""Per family (v,k,λ): exists rows reached by a transfer from an object in another group."""
import json, csv, re, collections, os, sys
here = os.path.dirname(__file__)
pred = json.load(open(os.path.join(here, 'pred_scan_400.json')))
scan = json.load(open(os.path.join(here, 'scan_400.json')))
rows = list(csv.DictReader(open(os.path.join(here, '..', '..', 'instances.csv'), encoding='utf-8')))
info = {}
for r in rows:
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]*)\]\)', r['key'])
    info[r['id']] = ((int(m[1]), int(m[2]), int(m[3])), tuple(int(x) for x in m[4].split(',') if x), r['status'])
# object -> its row group
obj_grp = {oid: tuple(o['ms']) for oid, o in scan.items()}
def canon(ms):
    from grp import type_of_ms
    return tuple(sorted((p, t) for p, t in type_of_ms(ms).items()))
sys.path.insert(0, here)
fam = collections.defaultdict(lambda: {'exists': set(), 'own': set(), 'cross': set(), 'open': set(), 'none': set()})
for nid, (vkl, g, st) in info.items():
    fam[vkl][st].add(nid)
for nid, srcs in pred.items():
    vkl, g, st = info[nid]
    for oid, N, Q, kind in srcs:
        if canon(obj_grp[oid]) == canon(g): fam[vkl]['own'].add(nid)
        else: fam[vkl]['cross'].add(nid)
tot_multi = 0; tot_cross = 0; lines = []
for vkl, f in sorted(fam.items()):
    if len(f['exists']) < 2: continue
    tot_multi += len(f['exists']); tot_cross += len(f['cross'] & f['exists'])
    lines.append(f"{vkl}: exists {len(f['exists'])}, reached from another group {len(f['cross'] & f['exists'])}, own-group hit only {len((f['own'] - f['cross']) & f['exists'])}, open {len(f['open'])}")
print('\n'.join(lines))
print('exists rows in families with >=2 exists:', tot_multi, 'reached by transfer from another group:', tot_cross)
