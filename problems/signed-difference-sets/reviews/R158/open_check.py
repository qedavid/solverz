import csv, collections, re, sys
rows = list(csv.DictReader(open(sys.argv[1], encoding='utf-8'), delimiter='\t'))
ns = [r for r in rows if r['gordon_v2.0']=='Open' and r['census']=='not-settled']
def v(r): return int(re.match(r'SDS\((\d+),', r['key']).group(1))
print('not settled', len(ns), 'max v', max(map(v,ns)))
small = sorted(ns, key=v)[:3]
for r in small: print(' smallest', r['key'], '|', r['claims'][:120])
lt200 = [r for r in ns if v(r)<200]
print('v<200', len(lt200), 'all claimed by johnson:', all('johnson' in r['claims'] for r in lt200))
noclaim = [r for r in ns if not any(src in r['claims'] for src in ('johnson','4ndrxxs','proofxiv','masselot','gokanakonda','gordon-v2.0:exists','gordon-v2.0:none'))]
print('no claim by any source', len(noclaim), 'smallest', min(noclaim,key=v)['key'] if noclaim else None)
print('distinct triples of not settled', len({r['key'].rsplit(',[',1)[0] for r in ns}))
cyc = [r for r in ns if re.search(r',\[\d+\]\)$', r['key'])]
print('cyclic', len(cyc))
