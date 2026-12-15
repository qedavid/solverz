import re, sys
sys.stdout.reconfigure(encoding="utf-8")
def entries(fn, start):
    t = "\n".join(open(fn, encoding="utf-8").read().splitlines()[start:])
    t = re.sub(r"\n\s*\d{3}\s*\n", "\n", t)
    parts = re.split(r"\n\s*\[(\d+)\]\s", "\n" + t)
    return {int(parts[i]): re.sub(r"\s+", " ", parts[i+1]).strip() for i in range(1, len(parts), 2)}
o, n = entries("old.txt", 7332), entries("new.txt", 7378)
for i in sorted(n):
    a, b = o.get(i, ""), n[i]
    if re.findall(r"\d+", a) != re.findall(r"\d+", b):
        print(i, "OLD:", a[:300]); print(i, "NEW:", b[:300]); print()
