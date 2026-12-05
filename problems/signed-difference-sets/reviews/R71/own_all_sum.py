import json, collections
c = collections.Counter(); kills = []; skrows = []
for l in open('own_all.jsonl'):
    r = json.loads(l)
    c[(r['status'], 'KILL' if r['kills'] else ('pass' if r['tried'] else 'nothing tried'), 'skips' if r['skips'] else '')] += 1
    if r['kills']: kills.append((r['id'], r['key'], r['status'], r['kills'][0]))
    if r['skips'] and not r['kills']: skrows.append(r['id'])
print(dict(c)); [print(k) for k in kills]; print('rows with skipped e (no kill):', len(skrows))
