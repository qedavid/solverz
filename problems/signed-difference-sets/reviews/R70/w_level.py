"""N20961 without Ma's step: W on H' = Z10 (fibres 28) with C5's residue mod 3 only (|W| <= 28, sum W^2 = 6084,
autocorrelation 6048, sum W = +-246, sum|W| <= 252), and without anything."""
from h6search import search
for M in (3,):
    cnt, nodes, found = search([2, 5], 28, 6084, 6048, 246, 252, M, cap=10**8, keep=3)
    print("W level, M", M, "vectors", cnt, "nodes", nodes, found)
