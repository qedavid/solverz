import rows
from collections import Counter, defaultdict
res = rows.results()
t = rows.by_row(res)
CHECKED = {"join", "ant", "search", "search2"}
def other(rid, me):
    return sorted(r for r, (o, _) in t[rid].items() if r != me and o == "none")
for me, pref in [("structure", None), ("transfer-b", None), ("transfer-c", None), ("transfer-a", None)]:
    c = Counter(); conflicts = []
    for rid, (o, idea, r) in res[me].items():
        if o != "none": continue
        tag = idea.split(" ")[0]
        oth = other(rid, me)
        sets = [r2 for r2, (o2, _) in t[rid].items() if o2 == "set"]
        if sets: conflicts.append((rid, sets))
        cls = "checked" if CHECKED & set(oth) else ("other" if oth else "alone")
        c[(tag, cls)] += 1
    print("==", me)
    for k in sorted(c): print("  ", k, c[k])
    print("  conflicts:", conflicts)
