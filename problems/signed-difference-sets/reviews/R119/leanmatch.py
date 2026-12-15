import csv,re,sys,collections
sys.stdout.reconfigure(encoding="utf-8")
rows=list(csv.DictReader(open('lean-statements.tsv',encoding='utf-8'),delimiter='\t'))
KEY=re.compile(r'^SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)$')
bad=[];C=collections.Counter()
for r in rows:
    v,k,l,ms=KEY.match(r['row_key']).groups(); ms=[int(x) for x in ms.split(',')]
    m=re.match(r'^\s*\(d : (.*?) → ℤ\) : ¬ ?(?:PQ\.)?SignedSet (\(?-?\d+\)?) (\(?-?\d+\)?) d\s*$',r['statement'])
    if not m: bad.append((r['row_key'],'shape',r['statement'])); continue
    grp,kk,ll=m.groups(); kk=int(kk.strip('()')); ll=int(ll.strip('()'))
    if kk!=int(k) or ll!=int(l): bad.append((r['row_key'],'params',r['statement'])); continue
    if grp=='V': C['V']+=1; continue
    zs=[int(x) for x in re.findall(r'ZMod (\d+)',grp)]
    if zs!=ms: bad.append((r['row_key'],'group',r['statement']))
    else: C['ok']+=1
print(C,len(bad)); [print(b) for b in bad[:20]]
