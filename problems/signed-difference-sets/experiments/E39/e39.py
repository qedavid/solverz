"""E39: integer counts on the plain contraction (`solver/src/bin/x_counts.rs`) on every case open in the input.

Usage (from the problem folder; the binary built with `cargo build --release --bin x_counts`):
  python experiments/E39/e39.py validate <instances.csv> <x_counts.exe> <work dir>
  python experiments/E39/e39.py run <instances.csv> <x_counts.exe> <work dir>
`validate` relabels the cases settled by the count criteria (Lean modules MarkedCountsRows, BoxRows and N27692, the example
after Proposition prop:marked) as open, hides the open ones, and expects a KILL on every one; x_counts itself first checks
that no case with a set is killed. `run` runs x_counts on the input's open cases. Both write `<name>.tsv` here:
id, key, verdict (KILL, open, skip), quotient, modulus.
"""
import csv
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).parent
BELOW_NORMAL = 0x00004000  # Windows process priority class
THREADS = 8
TIME_CAP_S = 3 * 3600
OPEN, EXISTS, HIDDEN = "open", "exists", "open-hidden"
KNOWN_MODULES = ("MarkedCountsRows", "BoxRows")
KNOWN_IDS = ("N27692",)
FIELDS = ("id", "key", "verdict", "quotient", "modulus")


def known_kill(r: dict) -> bool:
    module = r["lean"].split(".")[1] if r["lean"].count(".") >= 2 else ""
    return r["status"] == "none" and (module in KNOWN_MODULES or r["id"] in KNOWN_IDS)


def x_counts(exe: str, instances: Path, out: Path) -> str:
    """Runs x_counts below normal priority; returns its stderr (the validation line and the kill count)."""
    out.unlink(missing_ok=True)
    p = subprocess.run([exe, str(instances), str(THREADS), str(out)], capture_output=True, text=True,
                       timeout=TIME_CAP_S, creationflags=BELOW_NORMAL)
    if p.returncode != 0:
        sys.exit(f"x_counts failed ({p.returncode}): {p.stderr[-2000:]}")
    return p.stderr


def parse(out: Path) -> list[dict]:
    rows = []
    for line in out.read_text(encoding="utf-8").splitlines():
        f = line.split()
        verdict = f[3]
        rows.append({"id": f[0], "key": f[1], "verdict": verdict,
                     "quotient": f[4] if verdict == "KILL" else "", "modulus": f[5] if verdict == "KILL" else ""})
    return sorted(rows, key=lambda r: int(r["id"][1:]))


def write_tsv(name: str, rows: list[dict]) -> None:
    with (HERE / f"{name}.tsv").open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def main() -> None:
    mode, instances, exe, work = sys.argv[1], Path(sys.argv[2]), str(Path(sys.argv[3]).resolve()), Path(sys.argv[4])
    work.mkdir(parents=True, exist_ok=True)
    with instances.open(encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        header, rows = reader.fieldnames, list(reader)
    if mode == "validate":
        expected = {r["id"] for r in rows if known_kill(r)}
        for r in rows:
            r["status"] = OPEN if r["id"] in expected else HIDDEN if r["status"] == OPEN else r["status"]
        relabelled = work / "validate-instances.csv"
        with relabelled.open("w", encoding="utf-8", newline="") as f:
            w = csv.DictWriter(f, header, lineterminator="\n")
            w.writeheader()
            w.writerows(rows)
        log = x_counts(exe, relabelled, work / "validate.out")
        got = parse(work / "validate.out")
        write_tsv("validate", got)
        missed = sorted((r["id"] for r in got if r["verdict"] != "KILL"), key=lambda i: int(i[1:]))
        print(log.strip())
        print(f"known kills: {len(expected)}, run: {len(got)}, KILL: {len(got) - len(missed)}, missed: {missed}")
        assert {r["id"] for r in got} == expected, "not every known kill was run"
    elif mode == "run":
        log = x_counts(exe, instances, work / "run.out")
        got = parse(work / "run.out")
        write_tsv("counts", got)
        verdicts = {v: sum(r["verdict"] == v for r in got) for v in ("KILL", OPEN, "skip")}
        print(log.strip())
        print(f"open in the input: {sum(r['status'] == OPEN for r in rows)}, run: {len(got)}, {verdicts}")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
