# Recheck each Angle-1 kill at the multiplier t the ideator's script names (xlink.tsv), with the referee MILP.
import sys, os, json, ast, time, csv
sys.path.insert(0, os.path.dirname(__file__))
import xsolve
fam = {r["id"]: r for r in csv.DictReader(open("scratch/w19/fam/families.tsv", encoding="utf-8"), delimiter="\t")}
mode = sys.argv[1] if len(sys.argv) > 1 else "same"
for line in open("scratch/ideator/l2c/xlink.tsv", encoding="utf-8"):
    p = line.rstrip("\n").split("\t")
    if p[7] != "kill": continue
    info = ast.literal_eval(p[9]); t = info[-1][0]
    r = fam[p[0]]
    t0 = time.time()
    ac = (lambda nF: nF <= 64) if mode == "same" else (lambda nF: False)
    res, log = xsolve.test_row(json.loads(r["group"]), int(r["k"]), int(r["lam"]), only_t={t}, acheck=ac)
    print(p[0], r["v"], r["k"], r["lam"], r["group"], "t", t, res, log[-1] if log else "", "%.1fs" % (time.time() - t0), flush=True)
