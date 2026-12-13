"""For each methods.tsv label: the statement heading and every citation sentence up to the next statement."""
import re, sys, csv
from pathlib import Path
BS = chr(92)
P = Path(__file__).parent / "p2"
texts = {f.name: f.read_text(encoding="utf-8") for f in P.glob("*.tex")}
STMT = re.compile(re.escape(BS) + r"begin\{(theorem|proposition|corollary|lemma|definition|result|conjecture)\}")
KEY = re.compile(re.escape(BS) + r"cite|independent|due to|extends|compare|\bcf\b|see also|also in|goes back|follows|Schneider", re.I)
rows = list(csv.DictReader(open(Path(__file__).parent / "in/methods.tsv", encoding="utf-8"), delimiter="\t"))
want = sys.argv[1:]
done = set()
for r in rows:
    lab = r["paper_label"]
    if want and r["code"] not in want:
        continue
    if lab in done:
        print(f"## {r['code']} -> same label {lab}\n"); continue
    done.add(lab)
    L = BS + "label{" + lab + "}"
    hit = [(n, t) for n, t in texts.items() if L in t]
    if len(hit) != 1:
        print(f"## {r['code']} {lab}: {len(hit)} files"); continue
    n, t = hit[0]
    i = t.index(L)
    starts = [m.start() for m in re.finditer(re.escape(BS) + r"begin\{\w+\}", t[:i])]
    s = starts[-1] if starts else i
    endproof = t.find(BS + "end{proof}", i)
    nxt = STMT.search(t, i)
    e0 = nxt.start() if nxt else len(t)
    if endproof != -1 and endproof < e0:
        nxt2 = STMT.search(t, endproof)
        e0 = nxt2.start() if nxt2 else len(t)
    e = min(e0, s + 20000)
    body = t[s:e]
    line = t[:s].count("\n") + 1
    head = body.split("\n", 1)[0][:200]
    print(f"## {r['code']} {lab} {n}:{line}-{line + body.count(chr(10))}  HEAD: {head}")
    sents = re.split(r"(?<=[.;])\s+(?=[A-Z(" + re.escape(BS) + r"])", body.replace("\n", " "))
    for x in sents:
        if KEY.search(x):
            print("   -", x.strip()[:420])
    print()
