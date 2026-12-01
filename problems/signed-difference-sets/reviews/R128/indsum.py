"""Compare ind12 --listsonly (ind*.tsv) with E34's recorded and exact sizes: per used order, EQUAL / cut / DIFFER."""
import json, re, sys
for f in sys.argv[1:]:
    for ln in open(f, encoding="utf-8"):
        p = ln.rstrip("\n").split("\t")
        rid = p[0]; e34 = p[4][4:]; ec, el = e34.split("/", 1); el = json.loads(el)
        rec = json.loads(p[3][4:].split("/", 1)[1])
        m = re.search(r"contractions=(\d+)", ln); ic = int(m.group(1)) if m else None
        o = dict((u, s) for u, s in re.findall(r"u(\d+)[ABC]:(\w+)", ln))
        res = []
        for u in rec:
            s = o.get(u)
            res.append(f"u{u}:" + ("cut" if s in (None, "cut") else ("EQ" if int(s) == rec[u] else f"DIFF({s} vs {rec[u]})")))
        cflag = "EQ" if ic is not None and str(ic) == ec else f"c?({ic} vs {ec})"
        print(rid, "contr", cflag, " ".join(res), p[5])
