p = "report.md"
L = open(p, encoding="utf-8", newline="").read().split("\n")
bad = [i for i, x in enumerate(L) if x.startswith("ef{thm:parity}") or "\r" in x]
print(bad)
L = [x for i, x in enumerate(L) if not x.startswith("ef{thm:parity}")]
open(p, "w", encoding="utf-8", newline="").write("\n".join(L))
