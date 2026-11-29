"""Writes the data of the figures in figures/: build/fig-open.dat (the open cases by v, before and after) and build/figures.tex
(macros), from instances.csv at numbers.py's baseline tag with numbers.py's definitions. latexmk runs it after numbers.py;
it checks its totals against build/numbers.tex, so the plot agrees with the text."""
import csv
import importlib.util
import io
import re
from collections import Counter
from pathlib import Path

HERE = Path(__file__).parent
_spec = importlib.util.spec_from_file_location("p2_numbers", HERE / "numbers.py")  # not `numbers`: that is a stdlib module
nb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(nb)

BANDS = [(0, 100), (100, 200), (200, 300), (300, 400), (400, 500)]  # as numbers.py's openBand A-E (Section 7's table)
BAND_MACROS = ["openBandA", "openBandB", "openBandC", "openBandD", "openBandE"]
BAND_LABELS = ["$<100$", "$100$--$199$", "$200$--$299$", "$300$--$399$", "$400$--$499$"]
KEY = re.compile(r"SDS\((\d+),")


class Fate:
    """What became of a case listed as open in Gordon's table (numbers.py's split of `opened`)."""
    HE_WU = "heWu"    # settled by He and Wu (heWuSettled)
    OURS = "ours"     # our Solutions (ourRows)
    OTHER = "other"   # Lean, no Solution (leanOther: corrections, decided upstream first) and Gordon's own (gordonOwn)
    OPEN = "open"     # still open (stillOpen)


COLUMNS = [Fate.OPEN, Fate.OURS, Fate.OTHER, Fate.HE_WU]  # stacking order, bottom to top

# Figure of the contraction (Section 2): a real signed difference set on Z_6, contracted to Z_3 by x -> x mod 3.
CONTR_V, CONTR_H = 6, 3
CONTR_D = [1, 1, 0, 1, -1, 0]  # [0]+[1]+[3]-[4]: parameters (6,4,0), a CW(6,4)
CONTR_K, CONTR_LAM = 4, 0


def fate(r: dict) -> str:
    """numbers.py's definitions; each opened case gets exactly one (asserted in main)."""
    fates = []
    if not r["lean"] and any(m in r["evidence"] for m in nb.HE_WU_MARKS):
        fates.append(Fate.HE_WU)
    if r["lean"] and r["solution"]:
        fates.append(Fate.OURS)
    if r["lean"] and not r["solution"]:
        fates.append(Fate.OTHER)
    if r["status"] == "open":
        fates.append(Fate.OPEN)
    if r["status"] != "open" and not r["lean"] and Fate.HE_WU not in fates:
        fates.append(Fate.OTHER)  # numbers.py's upstream_only
    assert len(fates) == 1, (r["id"], fates)
    return fates[0]


def paper_number(numbers_tex: str, name: str) -> int:
    m = re.search(r"\\newcommand\{\\" + name + r"\}\{((?:[^{}]|\{,\})*)\}$", numbers_tex, re.M)
    assert m, f"{name} missing from build/numbers.tex (run numbers.py first)"
    return int(m.group(1).replace("{,}", ""))


def contraction() -> list[int]:
    """Checks CONTR_D is a signed difference set with its parameters and Lemma contraction for its coset sums; returns them."""
    D, v, c = CONTR_D, CONTR_V, CONTR_V // CONTR_H
    assert sum(d != 0 for d in D) == CONTR_K
    assert all(sum(D[x] * D[(x + g) % v] for x in range(v)) == CONTR_LAM for g in range(1, v))
    a = [sum(D[x] for x in range(v) if x % CONTR_H == h) for h in range(CONTR_H)]
    s = sum(D)
    assert s * s == CONTR_K + CONTR_LAM * (v - 1) and sum(a) == s
    assert sum(x * x for x in a) == CONTR_K + CONTR_LAM * (c - 1)
    assert all(sum(a[h] * a[(h + g) % CONTR_H] for h in range(CONTR_H)) == CONTR_LAM * c for g in range(1, CONTR_H))
    assert all(abs(x) <= c for x in a) and sum(map(abs, a)) <= CONTR_K and (CONTR_K - sum(map(abs, a))) % 2 == 0
    return a


def main() -> None:
    rows = list(csv.DictReader(io.StringIO(nb.baseline_text("instances.csv"))))
    opened = [r for r in rows if r["source"].startswith(nb.OPEN_IN_SOURCE)]
    by_band = [Counter() for _ in BANDS]
    for r in opened:
        v = int(KEY.match(r["key"]).group(1))
        (i,) = [i for i, (lo, hi) in enumerate(BANDS) if lo <= v < hi]
        by_band[i][fate(r)] += 1
    total = sum(by_band, Counter())

    paper = (nb.BUILD / "numbers.tex").read_text(encoding="utf-8")
    assert sum(total.values()) == paper_number(paper, "sourceOpen")
    assert total[Fate.HE_WU] == paper_number(paper, "heWuSettled")
    assert total[Fate.OURS] == paper_number(paper, "ourRows")
    assert total[Fate.OPEN] == paper_number(paper, "stillOpen")
    assert total[Fate.OTHER] == paper_number(paper, "leanOther") + paper_number(paper, "gordonOwn")
    for band, name in zip(by_band, BAND_MACROS):
        assert band[Fate.OPEN] == paper_number(paper, name), name

    lines = ["band\tlabel\t" + "\t".join(COLUMNS) + "\ttotal"]
    lines += [f"{i}\t{{{label}}}\t" + "\t".join(str(b[col]) for col in COLUMNS) + f"\t{sum(b.values())}"
              for i, (label, b) in enumerate(zip(BAND_LABELS, by_band))]
    a = contraction()
    macros = [nb.macro("figOpenOther", nb.fmt(total[Fate.OTHER])),
              nb.macro("figOpenLabels", ",".join(f"{i}/{sum(b.values())}/{{{nb.fmt(b[Fate.OPEN])}}}"
                                                 for i, b in enumerate(by_band))),  # band/bar height/open count
              nb.macro("figContrD", ",".join(f"{x}/{d}" for x, d in enumerate(CONTR_D))),
              nb.macro("figContrA", ",".join(f"{h}/{x}" for h, x in enumerate(a)))]
    nb.BUILD.mkdir(exist_ok=True)
    (nb.BUILD / "fig-open.dat").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    (nb.BUILD / "figures.tex").write_text("".join(macros), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
