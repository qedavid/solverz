import sys,os; D=sys.argv[1]; sys.path.insert(0,D); from load import *
O=ours(); T=theirs(); C=collections.Counter
def rd(n): return list(csv.DictReader(open(os.path.join(D,n+'.tsv'),encoding='utf-8'),delimiter='\t'))
x=rd('they_settle_we_open')
print('they settle we open by verdict,tier', C((r['their_verdict'],r['tier']) for r in x))
print('also_claimed', C(r['also_claimed_by'].split(' (')[0] for r in x).most_common(8))
print('novelty', C(r['novelty'] for r in x).most_common(12))
y=rd('we_settle_they_open'); print('we settle they open', C(r['our_status'] for r in y), C(bool(r['our_lean']) for r in y), C(bool(r['our_solution']) for r in y))
print('also', C(r['also_claimed_by'] for r in y).most_common(5))
a=rd('agree_none'); print('agree none lean ours', C(bool(r['our_lean']) for r in a), 'tier', C(r['tier'] for r in a))
e=rd('agree_exists'); print('agree exists', C(bool(r['our_lean']) for r in e))
print('bands they-settle-we-open', C(int(T[r['key']]['v'])//100 for r in x))
