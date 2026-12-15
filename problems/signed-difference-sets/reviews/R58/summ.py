"""Compact summary of bf_out*.jsonl: per tag counts of (piece sets equal, own join), and every row that disagrees."""
import json, collections, glob
seen = {}
for f in sorted(glob.glob('bf_out*.jsonl')):
    for l in open(f):
        d = json.loads(l); seen[d['id']] = d
c = collections.Counter(); bad = []
for i, d in seen.items():
    c[(d.get('tag'), d.get('piece_sets_equal'), d.get('own_join'))] += 1
    want = 'sat' if d.get('tag') == 'control-exists' else 'unsat'
    if d.get('piece_sets_equal') is not True or d.get('own_join') != want or d.get('classes_equal') is not True:
        bad.append((i, d.get('tag'), d.get('lists'), d.get('piece_sets_equal'), d.get('own_join'), d.get('engine_pieces'), d.get('error', '')[:80]))
print(len(seen), 'rows'); [print(' ', k, v) for k, v in sorted(c.items(), key=str)]
print('not agreeing / not decided:'); [print(' ', b) for b in bad]
