import re, sys
pat = re.compile(r"^\s*(Theorem|Lemma|Proposition|Corollary|Result|Definition|Example|Remark|Problem)(†?)\s+([0-9A-D]+\.[0-9]+)\b(.{0,70})")
for fn in sys.argv[1:]:
    out = []
    for line in open(fn, encoding="utf-8"):
        m = pat.match(line)
        if m: out.append(f"{m.group(1)}{m.group(2)} {m.group(3)}{m.group(4).rstrip()}")
    open(fn + ".heads", "w", encoding="utf-8").write("\n".join(out))
    print(fn, len(out))
