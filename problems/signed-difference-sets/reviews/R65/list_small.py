import csv, re, sys
sys.path.insert(0, '.')
from rule_scan import my_rule
from sdslib import WT
for r in csv.DictReader(open(WT + '/instances.csv', newline='', encoding='utf-8')):
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', r['key'])
    v, k, lam = int(m[1]), int(m[2]), int(m[3]); fac = [int(x) for x in m[4].split(',')]
    res = my_rule(v, k, lam, fac)
    if res and (res != 'open' or v <= 60) and v <= 120: print(r['id'], r['key'], r['status'], res, (r['evidence'] or '')[:50])
