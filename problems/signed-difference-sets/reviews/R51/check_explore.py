"""Exploration kills (scratch/p16) against the Lean rows: ids, quotient, weights."""
import re, ast
from rowparse import parse_all, PROB
P16 = PROB + "/scratch/p16"
rows = {r["id"]: r for r in parse_all()}
kf = [l.rstrip("\n").split("\t") for l in open(P16 + "/kills_final.tsv", encoding="utf-8")][1:]
kf = {int(x[0][1:]): x for x in kf}
certs = {}
for l in open(P16 + "/cert_all.out", encoding="utf-8"):
    m = re.match(r"N(\d+) OK \((\[.*?\]), (\d+)\)", l)
    if m: certs[int(m.group(1))] = ("all", ast.literal_eval(m.group(2)), int(m.group(3)))
for l in open(P16 + "/lean/cert_cut.out", encoding="utf-8"):
    m = re.match(r"N(\d+) OK (\d+) (\d+) (\[.*?\]) (\d+) (\[.*?\])", l)
    if m: certs[int(m.group(1))] = ("cut", ast.literal_eval(m.group(6)), int(m.group(2)), int(m.group(3)), ast.literal_eval(m.group(4)))
ok_np = {i for i, x in kf.items() if x[6] == "OK" and x[7] == ""}
pend = {i for i, x in kf.items() if x[7] == "pending"}
print("kills_final rows", len(kf), "cert OK not pending", len(ok_np), "pending", len(pend))
cut = {i for i, c in certs.items() if c[0] == "cut"}
print("cut certs", sorted(cut))
lean = set(rows)
print("lean - (ok_np | cut):", sorted(lean - (ok_np | cut)))
print("(ok_np | cut) - lean:", sorted((ok_np | cut) - lean))
print("lean & pending:", sorted(lean & pend))
print("not in Lean, not pending:", sorted(set(kf) - lean - pend), [(i, kf[i][3].strip(), kf[i][5]) for i in sorted(set(kf) - lean - pend)])
bad = 0
for i, r in sorted(rows.items()):
    x = kf.get(i)
    if x is None: print("not in kills_final", i); bad += 1; continue
    if x[1] != "SDS(%d,%d,%d,[%s])" % (eval("*".join(map(str, r["w_ms"]))), r["w_k"], r["w_lam"], ",".join(map(str, r["w_ms"])) ):
        print("key", i, x[1]); bad += 1
    c = certs.get(i)
    if c is None: print("no cert", i); bad += 1; continue
    if list(c[1]) != r["wt"]: print("weights differ", i, c[1], r["wt"]); bad += 1
    cnt = x[5].split()
    if cnt:
        p, j = int(cnt[0]), int(cnt[1])
        jl = 1
        rr = r["r"]
        while rr > 1: rr //= r["p"]; jl += 1
        if (p, j) != (r["p"], jl) and i not in cut: print("quotient differs", i, cnt, r["p"], jl, r["ks"]); bad += 1
        if i in cut and (c[2], c[3]) != (r["p"], jl): print("cut quotient differs", i, c, r["p"], jl); bad += 1
print("mismatches", bad)
