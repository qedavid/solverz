# collect.py: first decided record per id over the passes -> ../results.tsv; sets re-checked by check_set.py.
import json, glob, os, re
from check_set import check
import join as J
HERE = os.path.dirname(os.path.abspath(__file__))
best = {}
npass = {}
for pat, eng in (('p1_*.jsonl', 'spec.py'), ('p2_*.jsonl', 'spec2.py'), ('p3_*.jsonl', 'spec3.py')):
    for fn in sorted(glob.glob(os.path.join(HERE, pat))):
        for l in open(fn):
            try: d = json.loads(l)
            except Exception: continue
            d['engine'] = eng; d['file'] = os.path.basename(fn)
            npass.setdefault(d['id'], set()).add(pat[:2])
            if d['id'] not in best or (best[d['id']]['status'] == 'undecided' and d['status'] != 'undecided'): best[d['id']] = d
def num(i): return int(i[1:])
lines = ['id\tkey\toutcome\tidea\thow tested']
und = []
cnt = {}
for rid in sorted(best, key=num):
    d = best[rid]
    if d['status'] == 'undecided': und.append(d); continue
    if d['status'] == 'exists':
        inv, k, lam = J.parse_key(d['key'])
        good, why = check(k, lam, inv, d['set'])
        assert good, (rid, why)
        how = f"set found by the join with spectral lists ({d['engine']}); exact autocorrelation rechecked by check_set.py; set in eng/{d['file']}"
        idea = 'A1 spectral lists + join'
    else:
        reason = d['reason']
        if reason.startswith('no contraction'): idea = 'A1 spectral contraction list empty (C10)'
        elif reason.startswith('no channel'): idea = 'A1 spectral channel list empty (' + reason + ')'
        else: idea = 'A1 spectral lists + join (' + reason + ')'
        modeC = any(ch.get('mode') == 'C' and ch.get('engine') == 'spec' for ch in d.get('channels', []))
        if modeC: idea += '; A2 full solver on a channel without multipliers'
        how = f"join.py with list builders replaced ({d['engine']}), record in eng/{d['file']}; exploration, not Lean; rests on Tan Thm 3.4 (unless only mode C lists) and on floating-point LLL/Fincke-Pohst for completeness"
    cnt[(d['status'], idea.split(' (')[0])] = cnt.get((d['status'], idea.split(' (')[0]), 0) + 1
    lines.append(f"{rid}\t{d['key']}\t{'set' if d['status'] == 'exists' else 'none'}\t{idea}\t{how}")
open(os.path.join(HERE, '..', 'results.tsv'), 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print(len(best), 'rows run;', len(lines) - 1, 'decided;', len(und), 'undecided')
for k, v in sorted(cnt.items()): print(' ', k, v)
import collections
c = collections.Counter()
for d in und:
    r = d['reason']
    cuts = [str(ch.get('cut')) for ch in d.get('channels', []) if 'cut' in ch]
    c[(re.sub(r'\d+(,\d+)*', '#', r)[:50], tuple(sorted(set(re.sub(r'\d+', '#', x) for x in cuts))))] += 1
for k, v in c.most_common(12): print('  undecided', k, v)
json.dump({d['id']: dict(key=d['key'], set=d['set']) for d in best.values() if d['status'] == 'exists'}, open(os.path.join(HERE, '..', 'sets.json'), 'w'), indent=0)
