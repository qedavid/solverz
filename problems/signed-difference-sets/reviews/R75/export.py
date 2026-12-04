# Writes restriction problems (one per cyclic subgroup <t> of M, F nontrivial, m > 1, R <= MAXR) for the
# given row ids to stdout, in the format enumr reads. Usage: python export.py MAXR id1 id2 ...
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from grp import load_rows, restriction_problems

def emit(rid, row, prob, f):
    F, m = prob['F'], prob['m']
    f.write(f"P {rid} {prob['t']} {len(F)} {m} {row['k']} {row['lam']} {row['s']} {prob['R']}\n")
    f.write(' '.join(map(str, prob['orb'])) + '\n')
    f.write(f"{len(prob['tables'])}\n")
    for tb in prob['tables']: f.write(' '.join(map(str, tb)) + '\n')

if __name__ == '__main__':
    maxr = int(sys.argv[1]); rows = load_rows()
    for rid in sys.argv[2:]:
        r = rows[rid]; assert r['s_ok'], rid
        M, probs = restriction_problems(r['grp'], r['n'])
        for p in probs:
            if p['m'] <= 1 or len(p['F']) <= 1: 
                sys.stderr.write(f"{rid} t={p['t']} |F|={len(p['F'])} m={p['m']} skipped\n"); continue
            if p['R'] > maxr:
                sys.stderr.write(f"{rid} t={p['t']} |F|={len(p['F'])} m={p['m']} R={p['R']} over cap\n"); continue
            emit(rid, r, p, sys.stdout)
