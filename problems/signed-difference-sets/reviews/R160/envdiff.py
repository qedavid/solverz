"""Extract theorem-like environments at two commits and report changed bodies, keyed by label."""
import re, subprocess, sys, difflib
ENVS = r"(theorem|lemma|proposition|corollary|result|definition|example|remark|problem|conjecture|theoremd|propositiond|lemmad|corollaryd|resultd)"
P = "papers/P2/"
def files(rev):
    out = subprocess.run(["git", "ls-tree", "--name-only", rev, P + "sections/"], capture_output=True, text=True).stdout.split()
    return [f for f in out if f.endswith(".tex")]
def show(rev, f):
    return subprocess.run(["git", "show", f"{rev}:./{f}"], capture_output=True, text=True, encoding="utf-8").stdout
def envs(rev):
    d = {}
    for f in files(rev):
        t = show(rev, f)
        for m in re.finditer(r"\\begin\{" + ENVS + r"\}(\[[^\n]*?\])?(.*?)\\end\{\1\}", t, re.S):
            body = m.group(3)
            lab = re.search(r"\\label\{([^}]*)\}", body)
            key = lab.group(1) if lab else f"{f}:{body[:40]!r}"
            d[key] = (m.group(1), m.group(2) or "", re.sub(r"\s+", " ", body).strip(), f)
    return d
old, new = envs(sys.argv[1]), envs(sys.argv[2])
print("old", len(old), "new", len(new))
for k in old:
    if k not in new: print("REMOVED", k, old[k][0], old[k][3])
for k in new:
    if k not in old: print("ADDED", k, new[k][0], new[k][3])
for k in old:
    if k in new and old[k] != new[k]:
        o, n = old[k], new[k]
        print("=" * 30, k, o[0], "->", n[0], "|", o[1], "->", n[1] if o[1] != n[1] else "(same tag)")
        if o[2] != n[2]:
            ow, nw = o[2].split(" "), n[2].split(" ")
            sm = difflib.SequenceMatcher(None, ow, nw)
            for op, a1, a2, b1, b2 in sm.get_opcodes():
                if op != "equal":
                    print(f"  {op}: -[{' '.join(ow[a1:a2])}] +[{' '.join(nw[b1:b2])}]")
