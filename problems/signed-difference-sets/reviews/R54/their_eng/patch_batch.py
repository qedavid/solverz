# One-off patch: the adaptive ideal search of spec4.py processes its nodes in batches (one latmin call per batch;
# process start-up was the cost).
s = open('spec4.py', encoding='utf-8').read()
a = s.index("        def run_one(W, cap):\n")
b = s.index("        try: node(0, [])\n")
c = s.index("        sols = sorted(set(sols))\n        return np.array(sols, dtype=np.int64).reshape(len(sols), R.d)\n    combos = ")
new = '''        def run_batch(Ws, cap):
            """latmin on a list of lattices: [(closed?, [alpha, ...])] in order."""
            with open(path, 'w') as f:
                f.write('%d %d %d %d' % (d, len(Ws), target, cap) + chr(10) + Gline + chr(10))
                for W in Ws: f.write(' '.join(map(str, W.ravel().tolist())) + chr(10))
            out = subprocess.run([LATMIN, path], capture_output=True, text=True).stdout.split(chr(10))
            res = []
            for line in out:
                if line.startswith('L'): res.append([line.split()[2] == 'ok', []])
                elif line.startswith('v'):
                    p = line.split()
                    if int(p[1]) == target: res[-1][1].append(np.array([int(t) for t in p[2:]], dtype=object) @ Bas)
            if len(res) != len(Ws): raise Cut('latmin failed')
            return res
        stack = [(0, [])]
        try:
            while stack:
                if time.time() > deadline: raise Cut('time')
                batch = [stack.pop() for _ in range(min(ADAPT_BATCH, len(stack)))]
                st['lattices'] = st.get('lattices', 0) + len(batch)
                if st['lattices'] > ADAPT_LATTICES: raise Cut('adaptive lattices')
                Ws = [dual_basis(hnf_mod(np.vstack(rows), N), N) if rows else np.eye(d, dtype=np.int64) for t, rows in batch]
                inner = [i for i, (t, rows) in enumerate(batch) if t < len(pairs)]
                last = [i for i, (t, rows) in enumerate(batch) if t == len(pairs)]
                results = {}
                if inner:
                    for i, r_ in zip(inner, run_batch([Ws[i] for i in inner], ADAPT_CAP)): results[i] = r_
                if last:
                    for i, r_ in zip(last, run_batch([Ws[i] for i in last], FP_NODES)): results[i] = r_
                for i, (t, rows) in enumerate(batch):
                    ok, vecs = results[i]
                    if ok:
                        for al in vecs:
                            if R.is_norm(al, n): sols.append(tuple(int(x) for x in al))
                        continue
                    if t == len(pairs): raise Cut('fp nodes')
                    q, P, opts = pairs[t]
                    for opt in opts:
                        new = []
                        for i2, a_ in opt:
                            if a_ == 0: continue
                            T_, A = block(q, P, i2, a_)
                            new.append((N // q ** A) * T_)
                        stack.append((t + 1, rows + new))
        finally:
            try: os.remove(path)
            except OSError: pass
'''
s = s[:a] + new + s[c:]
old = "ADAPT_CAP = 20000 "
assert old in s
s = s.replace(old, "ADAPT_BATCH = 64          # nodes per latmin call in the adaptive search\nADAPT_CAP = 20000 ", 1)
open('spec4.py', 'w', encoding='utf-8').write(s)
print('patched')
