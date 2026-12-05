"""Per-Solution priority for 4ndrxxs-first rows, against Johnson's census (v1.1 file; record date as v1.0/v1.1 proxy)."""
import csv, collections, re, os
D = os.path.dirname(os.path.abspath(__file__)); P = os.path.normpath(os.path.join(D, '..', '..'))
c = list(csv.DictReader(open(os.path.join(D, '4ndrxxs-cases.tsv'), encoding='utf-8'), delimiter='\t'))
J = {r['key']: r for r in csv.DictReader(open(os.path.join(P, 'scratch/johnson/raw/data/sds-2026-11-v1.1/classification.csv'), encoding='utf-8'))}
w = csv.writer(open(os.path.join(D, 'tsv', '4ndrxxs-priority-by-row.tsv'), 'w', newline='', encoding='utf-8'), delimiter='\t')
w.writerow(['id', 'key', 'our_solution', 'our_first_push', 'johnson_verdict', 'johnson_min_record_date', 'first_public_record'])
for x in c:
    if x['first'] != 'theirs': continue
    j = J.get(x['key']); ds = re.findall(r'(2026-\d\d-\d\d)', j['record']) if j else []
    md = min(ds) if ds else ''
    if j is None or j['verdict'] == 'open': fp = '4ndrxxs 2026-11-28'
    elif md and md <= '2026-11-24': fp = 'Johnson v1.0 2026-11-25 (record-date proxy)'
    else: fp = '4ndrxxs 2026-11-28 unless in Johnson v1.0 (record dated >= 11-26 suggests v1.1)'
    w.writerow([x['id'], x['key'], x['our_solution'], x['our_first_push'], j['verdict'] if j else 'not in census', md, fp])
    if x['our_solution'] in ('Z92', 'Z75') and not fp.startswith('Johnson') or x['class'] == 'theirs only': print(x['id'], x['key'], x['our_solution'], fp[:40], j['verdict'] if j else '-')
