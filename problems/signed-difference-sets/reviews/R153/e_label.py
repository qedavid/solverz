"""Among the open cases labelled E (data/open/searches.tsv restricted to data/census/open.tsv), how many rest on a
reduction that only a review supports, and how many on an exact run with no second program."""
import csv, collections, re
open_ids = {r['id'] for r in csv.DictReader(open('data/census/open.tsv', encoding='utf-8'), delimiter='\t')}
rows = [r for r in csv.DictReader(open('data/open/searches.tsv', encoding='utf-8'), delimiter='\t') if r['id'] in open_ids]
by = collections.defaultdict(list)
for r in rows: by[r['id']].append(r)
E = {i: [x for x in rs if x['kind'] == 'exhaustive'] for i, rs in by.items() if any(x['kind'] == 'exhaustive' for x in rs)}
print('open cases', len(open_ids), 'with records', len(by), 'E', len(E))
def kind(red):
    if re.search(r'Lean|published', red): return 'lean/published'
    if re.search(r'R\d+ SURVIVES', red): return 'review only'
    return red[:40]
best = collections.Counter()
for i, recs in E.items():
    ks = {kind(x['reduction']) for x in recs}
    best['lean/published' if 'lean/published' in ks else ('review only' if 'review only' in ks else '|'.join(sorted(ks)))] += 1
print('E cases by strongest reduction support:', best.most_common())
noreview = sum(all('no Review' in x['evidence'] for x in recs) for recs in E.values())
print('E cases whose every exhaustive record says "validated, no Review":', noreview)
# overlap of the two groups, and E cases resting only on E32's exact lists
rev = {i for i, recs in E.items() if not any(kind(x['reduction']) == 'lean/published' for x in recs)}
nor = {i for i, recs in E.items() if all('no Review' in x['evidence'] for x in recs)}
e32 = {i for i, recs in E.items() if all('E32' in x['evidence'] for x in recs)}
print('review-only reduction', len(rev), '| no-Review evidence', len(nor), '| overlap', len(rev & nor), '| union', len(rev | nor))
print('E cases whose every exhaustive record is an E32 exact run:', len(e32))
print('reduction texts of review-only cases:', collections.Counter(x['reduction'][:60] for i in rev for x in E[i]).most_common(5))
# refined: Tan's theorem counts as published, a claim ID C<n> as Lean; 'as the source it checks' inherits from the case
def kind2(red):
    if re.search(r'Lean|published|Tan|\bC\d+', red): return 'lean/published'
    if re.search(r'R\d+', red): return 'review only'
    return 'other'
rev2 = {i for i, recs in E.items() if not any(kind2(x['reduction']) == 'lean/published' for x in recs)}
print('refined: E cases with no record whose reduction is Lean or published:', len(rev2),
      collections.Counter(x['reduction'][:50] for i in rev2 for x in E[i]).most_common(8))
