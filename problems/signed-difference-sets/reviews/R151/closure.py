"""Import closure of each earlier any-name module at its push: any sorry / axiom / native_decide in it?"""
import sys, re, json, collections
sys.path.insert(0, ".")
import leanidx as L
sys.stdout.reconfigure(encoding="utf-8")
hits = json.load(open("anyname-out.json"))
seen, cache, res = set(), {}, collections.Counter()
for key, date, c, ourdate, relthm, name, st in hits:
    if key in seen: continue
    seen.add(key)
    if c not in cache:
        files = L.lean_files(c)
        t, d = L.index(files)
        mods = {p.split("/lean/")[1][:-5].replace("/", "."): L.strip(x) for p, x in files.items()}
        cache[c] = (t, mods)
    t, mods = cache[c]
    mod = t[name][0][0].split("/lean/")[1][:-5].replace("/", ".")
    todo, clo = [mod], set()
    while todo:
        m = todo.pop()
        if m in clo or m not in mods: continue
        clo.add(m)
        todo += re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", mods[m], re.M)
    bad = sorted(m for m in clo if re.search(r"\bsorry\b|^\s*axiom\s|native_decide", mods[m], re.M))
    res[(c[:8], tuple(bad))] += 1
for k, v in res.items(): print(v, k)
