"""Every 'Word~\\ref{label}' in the paper's text and generated tables: does the word match the label's environment?"""
import re, glob
P = "papers/P2/"
files = glob.glob(P + "sections/*.tex") + glob.glob(P + "figures/*.tex") + [P + "build/" + f for f in
        ("reach.tex", "existence-methods.tex", "existence-credits.tex", "existence-triples.tex", "existence-nonmult.tex",
         "tab-smallest-open.tex", "census.tex", "numbers.tex", "sieve.tex", "numbers_open.tex", "method.tex", "existence.tex", "crosstables.tex", "figures.tex")]
env = {}
for f in glob.glob(P + "sections/*.tex"):
    for m in re.finditer(r"\\begin\{(\w+?)d?\}([^\n]*)", open(f, encoding="utf-8").read()):
        for l in re.findall(r"\\label\{([^}]*)\}", m.group(2)): env[l] = m.group(1)
W = {"Theorem": "theorem", "Theorems": "theorem", "Thm.": "theorem", "Thms.": "theorem", "Lemma": "lemma", "Lemmas": "lemma",
     "Proposition": "proposition", "Propositions": "proposition", "Prop.": "proposition", "Props.": "proposition",
     "Corollary": "corollary", "Corollaries": "corollary", "Cor.": "corollary", "Result": "result", "Results": "result",
     "Remark": "remark", "Rem.": "remark", "Example": "example", "Examples": "example", "Ex.": "example", "Definition": "definition", "Problem": "problem"}
bad = 0
for f in files:
    try: t = open(f, encoding="utf-8").read()
    except FileNotFoundError: continue
    for m in re.finditer(r"(\w+\.?)~\\ref\{([^}]*)\}", t):
        w, l = m.groups()
        if w in W and l in env and W[w] != env[l]:
            bad += 1; print(f.split("P2/")[-1], w, l, env[l])
print("mismatches", bad)
bad2 = 0
for f in files:
    try: t = open(f, encoding="utf-8").read()
    except FileNotFoundError: continue
    for m in re.finditer(r"(\w+\.?)~((?:\\ref\{[^}]*\}(?:\s*(?:,|--|and|or)~?\s*)?)+)", t):
        w = m.group(1)
        if w not in W: continue
        labs = re.findall(r"\\ref\{([^}]*)\}", m.group(2))
        for l in labs[1:]:
            if l in env and env[l] != W[w]:
                bad2 += 1; print("list:", f.split("P2/")[-1], w, labs, env[l])
print("list mismatches", bad2)
