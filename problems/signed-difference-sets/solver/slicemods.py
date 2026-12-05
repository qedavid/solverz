"""Move a part file's slice theorems into modules of at most `per` declarations (kernel memory grows over the
declarations of one module): `<Part>/S<NN>.lean`, each importing what the part imports; the part then imports them and
keeps the row theorems. Used by `mfrows.py` and `rigidrows.py` after they write a part. Standard library only.
"""
import re
from pathlib import Path

SLICE = re.compile(r"^theorem \S+_slice\d+ ")


def split(path, per=20):
    """Split the slice theorems of the part file `path`; returns the new modules' names."""
    path = Path(path)
    text = path.read_text(encoding="utf-8")
    head_end = text.index("set_option Elab.async false\n") + len("set_option Elab.async false\n")
    head, rest = text[:head_end], text[head_end:]
    ns = re.search(r"^namespace (\S+)$", head, re.M).group(1)
    tail_start = rest.rindex(f"end {ns}")
    body, tail = rest[:tail_start], rest[tail_start:]
    blocks = [b for b in re.split(r"\n\n+", body.strip("\n")) if b.strip()]
    slices = [b for b in blocks if SLICE.match(b)]
    others = [b for b in blocks if not SLICE.match(b)]
    if not slices:
        return []
    lean_root = next(p for p in path.parents if p.name == "lean")
    mod = ".".join(path.relative_to(lean_root).with_suffix("").parts)
    imports = re.findall(r"^public import \S+$", head, re.M)
    sub = path.with_suffix("")
    sub.mkdir(exist_ok=True)
    names = []
    opens = "".join(line + "\n\n" for line in re.findall(r"^open .*$", head, re.M))
    for i in range(0, len(slices), per):
        k = i // per
        name = f"{mod}.S{k:02d}"
        chunk = slices[i:i + per]
        mtext = ("module\n\n" + "\n".join(imports) + "\n\n/-!\n"
                 f"# Slices {i}–{i + len(chunk) - 1} of `{mod}`\n\n"
                 f"Moved out of the part so one module holds at most {per} kernel searches (generated).\n-/\n\n"
                 f"@[expose] public section\n\nnamespace {ns}\n\n{opens}set_option maxRecDepth 100000\n\n"
                 "-- one kernel check at a time\nset_option Elab.async false\n\n"
                 + "\n\n".join(chunk) + f"\n\nend {ns}\n")
        (sub / f"S{k:02d}.lean").write_text(mtext, encoding="utf-8", newline="\n")
        names.append(name)
    new_imports = "\n".join(imports + [f"public import {n}" for n in names])
    head = head.replace("\n".join(imports), new_imports, 1)
    path.write_text(head + "\n" + "\n\n".join(others) + "\n\n" + tail, encoding="utf-8", newline="\n")
    return names
