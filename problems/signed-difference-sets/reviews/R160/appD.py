"""Every numbered statement (and the three sentence labels) against Appendix D's rows."""
import re, glob
P = "papers/P2/sections/"
app = open(P + "appendix.tex", encoding="utf-8").read()
rowrefs = set(re.findall(r"^(?:[A-Za-z.~]+|Result)~\\ref\{([^}]*)\}", app, re.M))
heads = set(re.findall(r"\\ref\{([^}]*)\}", "\n".join(l.split("&")[0] for l in app.splitlines() if "&" in l)))
envs = []
for f in glob.glob(P + "*.tex"):
    if f.endswith("appendix.tex"): continue
    t = open(f, encoding="utf-8").read()
    for m in re.finditer(r"\\begin\{(theorem|lemma|proposition|corollary|result|example|theoremd|propositiond|lemmad|corollaryd|resultd|remark|definition)\}([^\n]*)", t):
        labs = re.findall(r"\\label\{([^}]*)\}", m.group(2))
        envs.append((m.group(1), labs, f.split("/")[-1].split("\\")[-1]))
miss = [(e, l, f) for e, l, f in envs if e in ("theorem", "lemma", "proposition", "corollary", "result", "example") and not any(x in heads for x in l)]
print("non-dagger statements", sum(e in ("theorem","lemma","proposition","corollary","result","example") for e,_,_ in envs), "without a row:", miss)
dag = [(e, l) for e, l, f in envs if e.endswith("d") and any(x in heads for x in l)]
print("dagger statements with a row", len(dag))
print("remarks", [(l, f) for e, l, f in envs if e == "remark"])
