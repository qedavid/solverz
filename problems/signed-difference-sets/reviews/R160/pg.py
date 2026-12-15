import sys, re
pages = open(sys.argv[1], encoding="utf-8").read().split("\f")
for pat in sys.argv[2:]:
    print(pat, [i + 1 for i, p in enumerate(pages) if re.search(pat, re.sub(r"\s+", " ", p))])
