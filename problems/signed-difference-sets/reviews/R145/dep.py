import re, subprocess, sys
W = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets'
P = 'problems/signed-difference-sets/lean/'
c, root = sys.argv[1], sys.argv[2]
def show(p): return subprocess.run(['git', '-C', W, 'show', c + ':' + p], capture_output=True).stdout.decode('utf-8', 'replace')
seen = set(); st = [root]; bad = []
while st:
    m = st.pop()
    if m in seen: continue
    seen.add(m); s = show(P + m.replace('.', '/') + '.lean')
    if re.search(r'\bsorry\b|^axiom |native_decide', re.sub(r'/-.*?-/|--[^\n]*', '', s, flags=re.S), re.M): bad.append(m)
    st += re.findall(r'^\s*(?:public\s+)?import\s+(SignedDifferenceSets[\w.]*)', s, re.M)
print(c, root, 'deps', len(seen), 'with sorry/axiom/native_decide:', bad)
