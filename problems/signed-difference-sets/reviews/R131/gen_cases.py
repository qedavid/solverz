"""Writes Cases70.lean: our IsSDS/HasSDS copied verbatim from lean/SignedDifferenceSets/Statement.lean, a bridge lemma
(his statement for G, k, λ implies ours), and per case `¬ HasSDS G k λ` proved by the bridge applied to `@<his
declaration>` (no implicit argument or instance inserted), with #print axioms.
Usage: python -I gen_cases.py <cases.tsv> <Statement.lean> [built modules list]   -> Cases<N>.lean next to this
script, N the number of cases whose module is in the list (all 70 without it)."""
import csv
import re
import sys
from pathlib import Path

CASES, STATEMENT = Path(sys.argv[1]), Path(sys.argv[2])
KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")

stmt = STATEMENT.read_text(encoding="utf-8")
defs = re.search(r"(/-- `D` marks each element.*?∃ D : G → SignType, IsSDS k lam D)\n", stmt, re.S).group(1)
rows = [r for r in csv.DictReader(CASES.open(encoding="utf-8"), delimiter="\t") if r["declaration"]]
if len(sys.argv) > 3:
    built = set(Path(sys.argv[3]).read_text(encoding="utf-8").split())
    rows = [r for r in rows if Path(r["file"]).stem in built]
OUT = Path(__file__).resolve().parent / f"Cases{len(rows)}.lean"
mods = sorted({Path(r["file"]).stem for r in rows})

out = [*(f"import {m}" for m in mods), "import Mathlib.Basic.Sign.Basic",
       "import Mathlib.Algebra.BigOperators.Ring.Finset", "",
       f"/-! R131: {len(rows)} of the 70 cases of the census that rest on A. J. Johnson's Lean package (v1.1), restated in our terms.",
       "`IsSDS` and `HasSDS` are copied verbatim from `lean/SignedDifferenceSets/Statement.lean` (approved",
       "2026-11-05); each theorem `¬ HasSDS G k λ` is proved from his declaration through `bridge`. -/", "",
       "set_option autoImplicit false", "", "namespace SignedDifferenceSets", "", defs, "",
       "/-- Johnson's nonexistence statement for `G`, `k`, `λ` implies ours. -/",
       "theorem bridge {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ}",
       "    (h : ∀ d : G → ℤ, ¬ RoundSix.PQ.SignedSet (k : ℤ) lam d) : ¬ HasSDS G k lam := by",
       "  rintro ⟨D, hk, hl⟩",
       "  refine h (fun x => (D x : ℤ)) ⟨fun x => ?_, ?_, fun t ht => ?_⟩",
       "  · rcases D x with _ | _ | _ <;> simp",
       "  · have sq : ∀ x, ((D x : ℤ)) ^ 2 = if D x ≠ 0 then 1 else 0 := by",
       "      intro x; rcases D x with _ | _ | _ <;> simp",
       "    simp only [sq, Finset.sum_boole, hk]",
       "  · rw [← hl t ht]",
       "    exact Finset.sum_congr rfl fun x _ => mul_comm _ _",
       "", "namespace R131", ""]
for r in rows:
    v, k, lam, fac = KEY.fullmatch(r["key"]).groups()
    group = " × ".join(f"ZMod {a}" for a in fac.split(","))
    name = r["id"].lower()
    out += [f"/-- {r['id']} {r['key']}: {r['declaration']} ({r['file']}). -/",
            f"theorem {name} : ¬ HasSDS ({group}) {k} ({lam}) :=",
            f"  bridge (G := {group}) (k := {k}) (lam := {lam}) @{r['declaration']}",
            f"#print axioms {name}", ""]
out += ["end R131", "", "end SignedDifferenceSets", ""]
OUT.write_text("\n".join(out), encoding="utf-8", newline="\n")
print(f"{OUT.name}: {len(rows)} theorems, {len(mods)} imports")
