"""Run z2row.run on rows of the ideator's z2_verdict.tsv (ids from argv or all DEAD rows)."""
import sys, json, ast
from z2row import run
rows=[l.rstrip('\n').split('\t') for l in open('../../ideator/g456w/z2_verdict.tsv')][1:]
sel=sys.argv[2:] or [r[0] for r in rows if r[8]=='DEAD']
cap=int(float(sys.argv[1]))
for r in rows:
    if r[0] not in sel: continue
    v,k,lam=ast.literal_eval(r[2]); grp=ast.literal_eval(r[3])
    Vf=[]
    for g in grp:
        while g%2==0: g//=2
        if g>1: Vf.append(g)
    res=run(v,k,lam,Vf,cap); res['id']=r[0]; res['ideator']=(r[6],r[7],r[8])
    print(json.dumps(res),flush=True)
