p = "report.md"
s = open(p, encoding="utf-8", newline="").read()
old = """Origin entries ("ours") and P2's counts of new sets need a line crediting A. Five of them A calls routine corrections
  (N61 is Z4, N170 is Z12, plus N672, N678, N735)."""
new = """Origin entries ("ours") and P2's counts of new sets need a line crediting A. Separately, A calls five of our Solution
  rows routine consequences of published constructions: N61 (Z4), N170 (Z12), N672, N678, N735 (Z14)."""
assert old in s
open(p, "w", encoding="utf-8", newline="").write(s.replace(old, new))
print("ok")
