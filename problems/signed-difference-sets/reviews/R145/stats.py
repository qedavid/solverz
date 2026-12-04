import csv, sys, collections
rows = list(csv.DictReader(open(sys.argv[1], encoding='utf-8', newline='')))
print(len(rows))
c = collections.Counter(r['lean_theorem'] for r in rows)
print('distinct theorems', len(c))
multi = {t:n for t,n in c.items() if n>1}
print('theorems with >1 row', len(multi), 'rows', sum(multi.values()))
single = [t for t,n in c.items() if n==1]
print('single-row theorems', len(single))
print(collections.Counter(r['answer'] for r in rows))
print(collections.Counter(bool(r['gordon_key']) for r in rows))
for t,n in sorted(multi.items(), key=lambda x:-x[1])[:15]: print(n,t)
# patterns of namespaces
pat = collections.Counter('.'.join(t.split('.')[1:-1]) if t.count('.')>1 else '(top)' for t in c)
print(pat.most_common(40))
