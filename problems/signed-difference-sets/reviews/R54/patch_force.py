# patch_force.py: one-off edit of xeng.py (single-ideal mode `force`, `lattices_only`); kept as a record of the change.
NL = chr(10)
s = open('xeng.py', encoding='utf-8').read()
if 'lattices_only' in s:
    raise SystemExit('already patched')
old = "def solve_in_lattice(M, n, BL, st, use_primes=True, close_cap=3000, final_cap=None, order='strong'):"
new = "def solve_in_lattice(M, n, BL, st, use_primes=True, close_cap=3000, final_cap=None, order='strong', force=None):"
assert old in s
s = s.replace(old, new)
old = "    node(fixed, ident, 0)" + NL + "    return sols" + NL
new = NL.join([
    "    if force is not None:",
    "        # one ideal only: force = {(q, i): a} for every prime; all its constraints at once, then the full enumeration",
    "        cons = [(primes_above(M, q), i, a) for (q, i), a in sorted(force.items())]",
    "        node(cons, ident, len(pairs))",
    "        return sols",
    "    node(fixed, ident, 0)",
    "    return sols",
    ""])
assert old in s
s = s.replace(old, new)
old = "    st['twists'] = len(reps)" + NL + "    sols = set()" + NL + "    for eps in reps:" + NL
new = "    st['twists'] = len(reps)" + NL + "    sols = [] if lattices_only else set()" + NL + "    for eps in reps:" + NL
assert old in s
s = s.replace(old, new)
old = "        if not BL: continue" + NL + "        st.bump('lattices_twist')" + NL + "        sols |= solve_in_lattice(M, n, BL, st, use_primes, close_cap, final_cap, order)" + NL
new = "        if not BL: continue" + NL + "        st.bump('lattices_twist')" + NL + "        if lattices_only: sols.append(BL); continue" + NL + "        sols |= solve_in_lattice(M, n, BL, st, use_primes, close_cap, final_cap, order)" + NL + "    if lattices_only: return sols" + NL
assert old in s
s = s.replace(old, new)
old = "def full_list(M, n, st=None, descent=True, use_primes=True, close_cap=3000, final_cap=None, order='strong', maxgens=2):"
new = "def full_list(M, n, st=None, descent=True, use_primes=True, close_cap=3000, final_cap=None, order='strong', maxgens=2, lattices_only=False):"
assert old in s
s = s.replace(old, new)
old = "    if not gens:" + NL + "        base = solve_in_lattice("
new = "    if not gens:" + NL + "        if lattices_only: return [[[1 if j == i else 0 for j in range(d)] for i in range(d)]]" + NL + "        base = solve_in_lattice("
assert old in s
s = s.replace(old, new)
open('xeng.py', 'w', encoding='utf-8').write(s)
print('patched')
