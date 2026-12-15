import csv, sys, collections
rows = list(csv.DictReader(open(sys.argv[1], encoding='utf-8'), delimiter='\t'))
C = collections.Counter
print('rows', len(rows))
print('v1.2', C(r['gordon_v1.2'] for r in rows))
print('v2.0', C(r['gordon_v2.0'] for r in rows))
op = [r for r in rows if r['gordon_v2.0'] in ('Open','?','open')]
print('v2 open', len(op))
print('status among v2 open', C(r['status'] for r in op))
print('census among v2 open', C(r['census'] for r in op))
print('first_public among v2 open, status settled', C(r['first_public'] for r in op if r['lean'] and r['solution']))
print('lean nonempty among open', sum(1 for r in op if r['lean']))
print('solution nonempty among open', sum(1 for r in op if r['solution']))
print('sieve family', C(r['sieve_family'] for r in op))
