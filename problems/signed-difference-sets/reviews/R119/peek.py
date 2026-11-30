import sys; sys.path.insert(0,sys.argv[1]); from load import *
O=ours(); T=theirs()
C=collections.Counter
print(len(O),len(T))
print(C(r['source'].split('@')[0] for r in O.values()), C(r['source'].split('@')[1] for r in O.values()))
print(C((r['source'].split('@')[0],r['status']) for r in O.values()))
print(C(r['verdict'] for r in T.values()), C(r['tier'] for r in T.values()))
missing=[k for k in T if k not in O]; print('their keys not in ours',len(missing),missing[:5])
openO={k for k,r in O.items() if r['source'].startswith('Open')}
print('our Open rows',len(openO),'their rows not Open in ours',len(set(T)-openO),'our Open not in theirs',len(openO-set(T)))
print(list(set(T)-openO)[:5], list(openO-set(T))[:5])
print(C(r['solution']!='' for r in O.values()))
print(C(r['also_claimed_by'] for r in T.values()).most_common(15))
