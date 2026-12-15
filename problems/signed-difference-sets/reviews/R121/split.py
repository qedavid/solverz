"""Split each <project>-cases.tsv by class into agree / conflict / theirs-only / ours-only TSVs."""
import csv, os
D = os.path.dirname(os.path.abspath(__file__))
for proj in ('masselot', 'gokanakonda', '4ndrxxs'):
    rows = list(csv.DictReader(open(os.path.join(D, proj + '-cases.tsv'), encoding='utf-8'), delimiter='\t'))
    for cls, tag in (('agree', 'agree'), ('CONFLICT', 'conflict'), ('theirs only', 'theirs-only'), ('ours only', 'ours-only')):
        sel = [r for r in rows if r['class'] == cls]
        with open(os.path.join(D, 'tsv', '%s-%s.tsv' % (proj, tag)), 'w', newline='', encoding='utf-8') as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0].keys()), delimiter='\t'); w.writeheader(); w.writerows(sel)
        print(proj, tag, len(sel))
