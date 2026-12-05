import sys,re,os; D=sys.argv[1]; sys.path.insert(0,D); from load import *
T=theirs(); C=collections.Counter
def latest(r):
    ds=re.findall(r'(2026-\d\d-\d\d)',r['record']); return (min(ds) if ds else '?')
print('earliest record date per decided row:',sorted(C(latest(r) for r in T.values() if r['verdict']!='open').items()))
x=list(csv.DictReader(open(os.path.join(D,'they_settle_we_open.tsv'),encoding='utf-8'),delimiter='\t'))
print('they-settle-we-open, earliest record date:',sorted(C(latest(T[r['key']]) for r in x).items()))
print(C(re.sub(r'-?2026-\d\d-\d\d.*','',f) for r in T.values() for f in r['record'].split(';') if r['verdict']!='open').most_common(60))
