"""Splits a generated `OddFibreRows/Part<NN>.lean` (`oddfibrerows.py join`) into smaller modules, so
that no module's build exceeds the memory budget.

`oddfibresplit.py <part> <chunks> [<dir>]`: `<dir>` (default `OddFibreRows`) under
`lean/SignedDifferenceSets/`; the channel list (`…Px…`, `…Lx`, `…VLx`) goes to
`Part<NN>x1 … x<chunks>`, the contraction list (`…Pc…`, `…Lc`, `…VLc`) to
`Part<NN>c1 … c<chunks>` (contiguous runs in file order with about the same number of theorems,
each importing the previous one), and `Part<NN>` keeps the join and the row theorem, importing the
last chunk of each. Declarations are moved verbatim; Lean rechecks everything.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "lean" / "SignedDifferenceSets"
NAME = re.compile(r"^(?:def|theorem) (\w+)", re.M)


def items(body):
    """Top-level declarations (with their doc comments), split at blank lines."""
    out, cur = [], []
    for line in body.split("\n"):
        if line == "":
            if cur:
                out.append("\n".join(cur))
                cur = []
        else:
            cur.append(line)
    if cur:
        out.append("\n".join(cur))
    return out


def kind(item):
    name = NAME.search(item).group(1)
    if re.match(r"^t?n\d+(Px|Lx|VLx)", name):
        return "x", name
    if re.match(r"^t?n\d+(Pc|Lc|VLc)", name):
        return "c", name
    return "main", name


def chunked(group, chunks):
    """Contiguous runs of the declarations in file order (so each uses only earlier ones), with
    about the same number of theorems each."""
    thms = [it for it in group if re.search(r"^theorem ", it, re.M)]
    per = -(-len(thms) // chunks)
    out, n = [[]], 0
    for it in group:
        if re.search(r"^theorem ", it, re.M):
            if n == per and len(out) < chunks:
                out.append([])
                n = 0
            n += 1
        out[-1].append(it)
    return out


def header(text):
    head, _, rest = text.partition("set_option Elab.async false\n")
    return head + "set_option Elab.async false\n", rest


def write(path, imports, doc, head, body, ns):
    head = re.sub(r"^public import .*$", "\n".join(f"public import {m}" for m in imports), head,
                  count=1, flags=re.M)
    head = re.sub(r"/-!\n.*?-/", doc, head, count=1, flags=re.S)
    path.write_text(head + "\n" + "\n\n".join(body) + "\n\nend " + ns + "\n", encoding="utf-8",
                    newline="\n")
    print("wrote", path)


def main():
    part, chunks = sys.argv[1], int(sys.argv[2])
    sub = sys.argv[3] if len(sys.argv) > 3 else "OddFibreRows"
    OUTDIR = LIB / sub
    MODULE = "SignedDifferenceSets." + sub.replace("/", ".")
    src = OUTDIR / f"{part}.lean"
    text = src.read_text(encoding="utf-8")
    head, rest = header(text)
    ns = re.search(r"^namespace (\S+)$", head, re.M).group(1)
    body = rest.rsplit("\nend " + ns, 1)[0]
    its = items(body)
    groups = {"x": [], "c": [], "main": []}
    for it in its:
        groups[kind(it)[0]].append(it)
    base = re.search(r"^public import (.*)$", head, re.M).group(1)
    last = {}
    for g, what in (("x", "channels of order 2"), ("c", "contractions")):
        if not groups[g]:
            continue
        prev = base
        cs = chunked(groups[g], chunks)
        for j, body_j in enumerate(cs, 1):
            name = f"{part}{g}{j}"
            doc = (f"/-!\n# {part}, the complete list of {what}, chunk {j} of {len(cs)}\n\n"
                   f"Split from `{part}` by `solver/oddfibresplit.py` (memory per module).\n-/")
            write(OUTDIR / f"{name}.lean", [prev], doc, head, body_j, ns)
            prev = f"{MODULE}.{name}"
        last[g] = prev
    first_doc = re.search(r"/-!\n.*?-/", head, re.S).group(0)
    lists = ", ".join(f"`{part}{g}*`" for g in last)
    doc = first_doc[:-2].rstrip() + f"\nThe lists are in {lists} (`solver/oddfibresplit.py`).\n-/"
    write(src, list(last.values()), doc, head, groups["main"], ns)


if __name__ == "__main__":
    main()
