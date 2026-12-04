# Run the ideator's own deg2 (brauer2.py) at cap 17 on N31860, which my enumerator kills at R = 17.
import sys, json, math
sys.path.insert(0, 'scratch/ideator/l1')
import brauer2
brauer2.MAXORB = 17
r = [x for x in json.load(open('scratch/ideator/l1/rows.json')) if x['id'] == 'N31860'][0]
M, out = brauer2.fixdata(r['grp'], r['n'])
print(r['id'], r['v'], r['k'], r['lam'], r['n'], r['grp'], 's', r['s'], '|M|', len(M))
for (d, F, gg, orbs) in out:
    if gg <= 1 or len(F) <= 1 or len(orbs) > 17: print(' skip d', d, '|F|', len(F), 'm', gg, 'R', len(orbs)); continue
    print(' d', d, '|F|', len(F), 'm', gg, 'R', len(orbs), '->', brauer2.deg2(F, orbs, r['grp'], gg, r['k'], r['lam'], r['s']), flush=True)
