import sys,os,re; D=sys.argv[1]; sys.path.insert(0,D); from load import *
sys.stdout.reconfigure(encoding='utf-8')
O=ours(); T=theirs(); C=collections.Counter
S={r['key']:r for r in csv.DictReader(open(os.path.join(D,'instances-b6867622.csv'),encoding='utf-8'))}
rows=collections.defaultdict(list)
for k,o in O.items():
    for z in re.findall(r'Z\d+',o['solution']): rows[z].append(k)
pb=list(csv.reader(open(os.path.join(D,'priority-by-solution.tsv'),encoding='utf-8'),delimiter='\t'))
hdr=pb[0]+['settled_same_in_solverz@b6867622(2026-11-19)','first_recorded_here_Aug2026']
out=[hdr]
for r in pb[1:]:
    z=r[0]; ks=rows[z]
    s=sum(1 for k in ks if S[k]['status']==O[k]['status'])
    a=sum(1 for k in ks if k in T and T[k]['first_recorded_here'])
    out.append(r+[str(s),str(a)])
csv.writer(open(os.path.join(D,'priority-by-solution.tsv'),'w',newline='',encoding='utf-8'),delimiter='\t').writerows(out)
print('snapshot settled vs now on their rows:',C((S[k]['status'],O[k]['status']) for k in T))
for r in out[1:]:
    if int(r[4])>0 and int(r[-2])<int(r[4]): print(r[0],'they',r[4],'ours@11-19',r[-2],'aug',r[-1])
print('aug-dated rows that are in Z:',sum(int(r[-1]) for r in out[1:]))
