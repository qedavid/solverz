"""Patch ind.rs: lazy fibre generation in the column DFS (replaces section 3 of main)."""
p = "ind.rs"
s = open(p, encoding="utf-8").read()
a = s.index("    // 3. per contraction: fibres and the column DFS")
new = open("section3.rs.txt", encoding="utf-8").read()
s = s[:a] + new
open(p, "w", encoding="utf-8").write(s)
