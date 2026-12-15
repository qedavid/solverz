"""R5: positive control for the N7302 path: O235's own Delta (175,111,11 on [5,35]); the joint search must find a solution
at every coset x0 (both as stored and negated)."""
import math
from joint import joint
WT = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
L = open(WT + "/objects/O235.txt").read().split("\n"); D = {}
for l in L[1:]:
    t = l.split()
    if t: D[(int(t[0]) % 5, int(t[1]) % 5, int(t[1]) % 7)] = 1 if t[-1] == "+" else -1
s = sum(D.values()); X0 = [sum(c for (a, b, x), c in D.items() if x == y) for y in range(7)]
Delta = [z // 5 for z in X0]; k, lam = 111, 11; C = k + lam * 4 - (k + lam * 24) // 5
print("s", s, "Delta", Delta)
for sg in (1, -1):
    for x0 in range(7):
        no, sols, nodes, cut = joint(5, 2, C, sg * s, [sg * d for d in Delta], x0, cap=5 * 10**6, want=1)
        print("sign", sg, "x0", x0, "options", no, "found" if sols else "NONE", nodes, "CUT" if cut else "", flush=True)
