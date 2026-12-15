# patch_order.py: one-off edit of xrow.py: order the classes so that cheap subgroups of the dual complete first
# (greedy: the subgroup whose not yet placed classes have the smallest product of list sizes). Kept as a record.
NL = chr(10)
s = open('xrow.py', encoding='utf-8').read()
if 'greedy order' in s:
    raise SystemExit('already patched')
old = "    cyc_reps, sub_idx = [None] * nc, [None] * nc" + NL
new = NL.join([
    "    if reorder:",
    "        # greedy order: repeatedly the subgroup whose unplaced classes have the smallest product of list sizes;",
    "        # inside a subgroup by character order, so every class still comes after the classes inside its <chi>",
    "        import math as _m",
    "        inside_of = [[q for q, c in enumerate(classes) if c['rep'] in S] for S in subs]",
    "        sizes_of = [len(S) for S in subs]",
    "        lg = [_m.log(max(1, len(c['co']))) for c in classes]",
    "        placed, order = {0}, [0]",
    "        while len(order) < nc:",
    "            best = None",
    "            for ins, sz in zip(inside_of, sizes_of):",
    "                rest = [q for q in ins if q not in placed]",
    "                if not rest: continue",
    "                key = (round(sum(lg[q] for q in rest), 9), sz)",
    "                if best is None or key < best[0]: best = (key, rest)",
    "            for q in sorted(best[1], key=lambda q: (classes[q]['w'], q)):",
    "                placed.add(q); order.append(q)",
    "        classes = [classes[q] for q in order]",
    "    cyc_reps, sub_idx = [None] * nc, [None] * nc",
    ""])
assert old in s
s = s.replace(old, new)
old = "def decide(inv, k, lam, sec=300, sub_cap=3000, normalise=True, tests=True, count_all=False, engine='rust'):"
new = "def decide(inv, k, lam, sec=300, sub_cap=3000, normalise=True, tests=True, count_all=False, engine='rust', reorder=True):"
assert old in s
s = s.replace(old, new)
# info['sizes'] is taken before the reorder; refresh it after
old = "    cyc_reps, sub_idx = [None] * nc, [None] * nc" + NL
new = "    info['sizes'] = [len(c['co']) for c in classes]" + NL + old
s = s.replace(old, new)
open('xrow.py', 'w', encoding='utf-8').write(s)
print('patched')
