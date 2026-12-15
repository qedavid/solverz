import sys,os,re; D=sys.argv[1]; sys.path.insert(0,D); from load import *
sys.stdout.reconfigure(encoding='utf-8')
O=ours(); T=theirs(); C=collections.Counter
S={r['key']:r for r in csv.DictReader(open(os.path.join(D,'instances-b6867622.csv'),encoding='utf-8'))}
M={'no set':'none','set':'exists','open':'open'}
def grp(z):
    i=int(z[1:]); return 'Z1-Z33' if i<=33 else 'Z34-Z45' if i<=45 else 'Z46-Z50' if i<=50 else 'Z51-Z101' if i<=101 else 'Z102-Z110'
def ver(r):
    ds=re.findall(r'(2026-\d\d-\d\d)',r['record'])
    if not ds: return 'undated'
    m=min(ds); return 'v1.0?' if m<='2026-11-24' else ('v1.1' if m>='2026-11-26' else '11-25')
agg=collections.defaultdict(C); other=C(); otherrows=collections.defaultdict(list); nosolverz=C()
for k,o in O.items():
    zs=re.findall(r'Z\d+',o['solution'])
    if not zs: continue
    g=grp(zs[0]); a=agg[g]; a['rows']+=1
    t=T.get(k)
    if not t: a['not v2.0 Open']+=1; continue
    if M[t['verdict']]!=o['status']: a['they open']+=1; continue
    a['they settle']+=1; a[ver(t)]+=1
    if S[k]['status']==o['status']: a['public@11-19']+=1
    n=t['novelty']; srcs=[s.strip() for s in n[len('found in '):].split(',')] if n.startswith('found in') else []
    if 'solverz' not in srcs: a['census lacks solverz']+=1
    for s in srcs:
        if s!='solverz': other[s]+=1; otherrows[s].append(zs[0])
    if srcs and 'solverz' not in srcs: nosolverz[','.join(srcs)]+=1
    ac=t['also_claimed_by']
    for s in ['ProofXiv 16 Nov','ProofXiv 19 Nov','nlarch','farev']:
        if s in ac: a['also:'+s]+=1
for g in ['Z1-Z33','Z34-Z45','Z46-Z50','Z51-Z101','Z102-Z110']: print(g,dict(agg[g]))
print('other sources in novelty (rows of our Z):',other.most_common())
for s in other: print(s, C(otherrows[s]).most_common(12))
print('rows of our Z whose census label lacks solverz but names others:',nosolverz.most_common())
