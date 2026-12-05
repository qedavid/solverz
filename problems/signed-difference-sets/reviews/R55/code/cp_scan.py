import rows, cp, collections, json
inst = rows.instances(); res = rows.results(); t = rows.by_row(res)
cnt = collections.Counter(); kills = {}
for rid, I in inst.items():
    if I['k'] - I['lam'] < 1: continue
    w = cp.kill(I['v'], I['k'], I['lam'], I['shape'])
    if w == "params": cnt[(I['status'], 'params')] += 1; continue
    cnt[(I['status'], 'kill' if w else 'pass')] += 1
    if w: kills[rid] = w
    if w and I['status'] == 'exists': print("VIOLATION", rid, I['key'], w)
for k_ in sorted(cnt): print(k_, cnt[k_])
json.dump(kills, open('../cp_kills.json', 'w'), indent=0)
# compare with transfer A T-A7 rows and transfer B P1 rows
for rnd, pref in (("transfer-a", "T-A7"), ("transfer-b", "P1")):
    claimed = {rid for rid, (o, idea, r) in res[rnd].items() if o == 'none' and idea.startswith(pref)}
    print(rnd, pref, "claimed", len(claimed), "mine kill", len(claimed & set(kills)), "missing", sorted(claimed - set(kills)))
