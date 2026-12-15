import sys
sys.stdout.reconfigure(encoding='utf-8')
B=chr(92)
f=sys.argv[1]; a=int(sys.argv[2]) if len(sys.argv)>2 else 1; b=int(sys.argv[3]) if len(sys.argv)>3 else 10**9
L=open('../../../papers/P2/sections/'+f+'.tex',encoding='utf-8').read().split('\n')
inp=0
for i,l in enumerate(L,1):
    if i<a or i>b: continue
    if B+'begin{proof}' in l: inp=i; continue
    if inp and B+'end{proof}' in l: print(f'{i}: [proof {inp}-{i}]'); inp=0; continue
    if inp or not l.strip(): continue
    print(f'{i}: {l}')
