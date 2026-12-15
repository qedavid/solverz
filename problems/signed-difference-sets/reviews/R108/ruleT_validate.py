# Validate the rule T brute force of ex_ruleR.py on a case that exists: the (15,7,3) Singer set on Z_15 = Z_3 x Z_5.
import itertools
def ruleT_count(p, r, t, B, M):
    orbT = {w: min((w * pow(t, e, r)) % r for e in range(r)) for w in range(r)}
    reps = sorted(set(orbT.values())); sols = 0
    for vals in itertools.product(range(-B, B+1), repeat=(p-1)*len(reps)):
        y = [[0]*r] + [[vals[(i-1)*len(reps) + reps.index(orbT[w])] for w in range(r)] for i in range(1, p)]
        if any(abs(y[i][w] - y[j][w]) > B for w in range(r) for i in range(p) for j in range(p)): continue
        if sum(p*sum(y[i][w]**2 for i in range(p)) - sum(y[i][w] for i in range(p))**2 for w in range(r)) != (p-1)*M: continue
        if all(sum(y[i][w]*(y[i][(w+g) % r] - y[(i+h) % p][(w+g) % r]) for w in range(r) for i in range(p)) == (M if g == 0 else 0)
               for g in range(r) for h in range(1, p)): sols += 1
    return sols
D = {0, 1, 2, 4, 5, 8, 10}
assert all(sum(1 for x in D if (x+g) % 15 in D) == 3 for g in range(1, 15)), "not a (15,7,3) set"
print("(15,7,3), p=3 r=5 t=4 B=2 M=4: solutions", ruleT_count(3, 5, 4, 2, 4), "(expect > 0)")
print("(69,64,25), p=3 r=23 t=25 B=2 M=39: solutions", ruleT_count(3, 23, 25, 2, 39), "(0 = excluded)")
