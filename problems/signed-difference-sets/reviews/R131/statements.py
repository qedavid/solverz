"""Mechanical part of the statement check (R131 F2, F4).
(1) Each cited declaration against its case key: full name (namespace at the declaration), group (abbrevs resolved)
    equal to the ZMod product of the key's invariant factors, k, lambda, direction, the predicate resolving to
    RoundSix.PQ.SignedSet (its only definition in the package).
(2) Every file of the import closure (and, for definitions, the whole package) for constructs that change meaning
    or run code at elaboration.
Usage: python -I statements.py <Johnson lean package dir> <cases.tsv> <closure.txt>"""
import csv
import re
import sys
from collections import Counter
from math import prod
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
PKG, CASES, CLOSURE = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")
NS = re.compile(r"^\s*(namespace|end|section)\b\s*([A-Za-z0-9_.']*)", re.M)
ABBREV = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:abbrev|def)\s+([A-Za-z0-9_']+)\s*:=\s*(.+)$", re.M)
PRED = "RoundSix.PQ.SignedSet"

files = {p: (PKG / p).read_text(encoding="utf-8") for p in
         [l.split("\t")[1] for l in CLOSURE.read_text(encoding="utf-8").splitlines() if l]}
everything = {f.relative_to(PKG).as_posix(): f.read_text(encoding="utf-8") for f in PKG.rglob("*.lean")}

# --- the predicate: exactly one definition named SignedSet in the whole package, the structure in PQ.lean
defs = [(p, m.group(0).strip()) for p, t in everything.items()
        for m in re.finditer(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:structure|class|def|abbrev|"
                             r"inductive|theorem|opaque|axiom)\s+(?:[A-Za-z0-9_.']*\.)?SignedSet\b.*$", t, re.M)]
print("definitions named SignedSet in the package:", defs)
assert len(defs) == 1 and defs[0][0] == "formal-round6/PQ.lean"

# group abbreviations defined anywhere in the closure (name -> text)
abbrevs = {m.group(1): m.group(2).strip() for t in files.values() for m in ABBREV.finditer(t)}


def resolve(g: str) -> str:
    for _ in range(5):
        g = re.sub(r"\b([A-Z][A-Za-z0-9_']*)\b", lambda m: f"({abbrevs[m.group(1)]})" if m.group(1) in abbrevs
                   and m.group(1) not in ("ZMod",) else m.group(1), g)
    g = re.sub(r"\(\s*(ZMod \d+)\s*\)", r"\1", g).strip()
    return g[1:-1] if g.startswith("(") and g.endswith(")") and g.count("(") == 1 else g  # an abbrev's outer parens


def namespace_at(text: str, pos: int) -> str:
    stack = []
    for m in NS.finditer(text[:pos]):
        kind, name = m.groups()
        if kind in ("namespace", "section"):
            stack.append((kind, name))
        elif stack:
            stack.pop()
    return ".".join(n for k, n in stack if k == "namespace" and n)


def opens_at(text: str, pos: int) -> set[str]:
    return {o for m in re.finditer(r"^\s*open\s+(?:scoped\s+)?([^\n]+?)(?:\s+in)?$", text[:pos], re.M)
            for o in m.group(1).split()}


bad = 0
rows = [r for r in csv.DictReader(CASES.open(encoding="utf-8"), delimiter="\t") if r["declaration"]]
print(f"{len(rows)} citations")
for r in rows:
    v, k, lam, fac = KEY.fullmatch(r["key"]).groups()
    fac = [int(x) for x in fac.split(",")]
    group = " × ".join(f"ZMod {a}" for a in fac)
    text = files[r["file"]]
    short = r["declaration"].rsplit(".", 1)[1]
    decl = re.compile(rf"^(\s*)(?:(private|protected)\s+)?theorem\s+{re.escape(short)}\s+(.*?):=", re.M | re.S)
    ms = list(decl.finditer(text))
    checks = {"declared once": len(ms) == 1}
    if ms:
        m = ms[0]
        sig = " ".join(m.group(3).split())
        sm = re.fullmatch(r"\((\w+) : (.+?) → ℤ\) : ¬ ?((?:[A-Za-z0-9_]+\.)*SignedSet) \(?(-?\d+)\)? \(?(-?\d+)\)? (\w+)", sig)
        checks["signature shape (d : G → ℤ) : ¬ SignedSet k λ d"] = bool(sm)
        checks["not private"] = m.group(2) is None
        ns = namespace_at(text, m.start())
        checks["full name = cited"] = f"{ns}.{short}" == r["declaration"]
        if sm:
            var, g, pred, kk, ll, var2 = sm.groups()
            ops = opens_at(text, m.start())
            # pred must resolve to RoundSix.PQ.SignedSet: written in full, or via an open / the enclosing namespace
            prefixes = {""} | {o + "." for o in ops} | {".".join(ns.split(".")[:i]) + "." for i in range(1, len(ns.split(".")) + 1)}
            checks["predicate = RoundSix.PQ.SignedSet"] = any(p + pred == PRED for p in prefixes)
            checks["same variable"] = var == var2
            checks["group = key's ZMod product"] = resolve(g) == group
            checks["k = key"] = int(kk) == int(k)
            checks["lambda = key"] = int(ll) == int(lam)
            sigshow = f"G={resolve(g)} k={kk} λ={ll}"
        else:
            sigshow = sig[:90]
    checks["factors: product v, divisor chain"] = prod(fac) == int(v) and all(b % a == 0 for a, b in zip(fac, fac[1:]))
    fails = [c for c, ok in checks.items() if not ok]
    bad += bool(fails)
    print(f"{r['id']:7} {r['key']:28} {r['declaration']:62} {sigshow:40} {'OK' if not fails else 'FAIL ' + '; '.join(fails)}")
print("citations failing:", bad)

# --- (2) constructs, over the closure (102 files) and the whole package
TOKENS = ["sorry", "admit", "axiom", "native_decide", "native", "ofReduceBool", "trustCompiler", "implemented_by",
          "extern", "unsafe", "opaque", "skipKernelTC", "debug.", "addDecl", "Environment", "Lean.", "import Lean",
          "elab", "elab_rules", "macro", "macro_rules", "syntax", "notation", "infix", "prefix", "postfix",
          "run_cmd", "run_tac", "run_elab", "#eval", "#exit", "initialize", "IO.", "unsafeCast", "csimp",
          "instance", "attribute", "set_option", "decide +kernel", "Decidable"]
for label, src in (("closure", files), ("package", everything)):
    cnt = Counter()
    per = {}
    for p, t in src.items():
        body = re.sub(r"/-.*?-/", " ", t, flags=re.S)  # drop comments (docstrings included)
        body = re.sub(r"--[^\n]*", " ", body)
        for tok in TOKENS:
            n = len(re.findall(rf"(?<![A-Za-z0-9_]){re.escape(tok)}(?![A-Za-z0-9_])" if tok[-1].isalnum() else re.escape(tok), body))
            if n:
                cnt[tok] += n
                per.setdefault(tok, set()).add(p)
    print(f"\n[{label}: {len(src)} files] construct counts (comments stripped):")
    for tok in TOKENS:
        if cnt[tok]:
            print(f"  {tok!r}: {cnt[tok]} in {len(per[tok])} files" + (f" {sorted(per[tok])[:6]}" if len(per[tok]) <= 6 else ""))
    opts = Counter(m.group(1) for t in src.values() for m in re.finditer(r"set_option\s+([A-Za-z0-9_.]+)", t))
    print("  set_option names:", dict(opts))
    insts = sorted({" ".join(m.group(0).split())[:150] for t in src.values()
                    for m in re.finditer(r"^\s*(?:@\[[^\]]*\]\s*)?(?:local\s+|scoped\s+)?(?:noncomputable\s+)?instance\b[^\n]*", t, re.M)})
    print(f"  instance declarations ({len(insts)} distinct lines):")
    for i in insts:
        print("   ", i)
    attrs = sorted({" ".join(m.group(0).split())[:150] for t in src.values()
                    for m in re.finditer(r"^\s*attribute\b[^\n]*", t, re.M)})
    print(f"  attribute commands ({len(attrs)}):", attrs)
