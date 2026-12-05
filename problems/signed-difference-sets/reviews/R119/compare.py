import sys,os; D=sys.argv[1]; sys.path.insert(0,D); from load import *
O=ours(); T=theirs()
M={'no set':'none','set':'exists','open':'open'}
cats=collections.defaultdict(list)
for k,t in T.items():
    o=O[k]; a=M[t['verdict']]; b=o['status']
    if a!='open' and b!='open' and a!=b: c='conflict'
    elif a!='open' and b!='open': c='agree_'+a
    elif a!='open': c='they_settle_we_open'
    elif b!='open': c='we_settle_they_open'
    else: c='both_open'
    cats[c].append(k)
for c,v in sorted(cats.items()): print(c,len(v))
cols=['key','id','our_status','our_lean','our_solution','our_evidence','their_verdict','tier','record','critic','also_claimed_by','first_recorded_here','novelty']
for c,v in cats.items():
    with open(os.path.join(D,c+'.tsv'),'w',encoding='utf-8',newline='') as f:
        w=csv.writer(f,delimiter='\t'); w.writerow(cols)
        for k in v:
            o=O[k];t=T[k]
            w.writerow([k,o['id'],o['status'],o['lean'],o['solution'],o['evidence'][:200],t['verdict'],t['tier'],t['record'],t['critic'],t['also_claimed_by'],t['first_recorded_here'],t['novelty']])
