"""Writes build_times.tsv: per Lean module its newest lake job time from the git-ignored build logs in scratch/,
so the paper's build numbers read a committed file. Same rule as stats.py (`log_times`): `Built <Module> (<N>s)`,
newest log by mtime. Run: python build_times.py (from anywhere), after stats.py.
"""
import csv
import sys
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import stats  # noqa: E402

OUT = HERE / "build_times.tsv"
COLUMNS = ("module", "seconds", "log", "log_mtime_utc")


def main() -> None:
    best, _, _ = stats.log_times()
    with OUT.open("w", encoding="utf-8", newline="\n") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(COLUMNS)
        for mod, (sec, mtime, log) in sorted(best.items()):
            w.writerow((mod, sec, log, datetime.fromtimestamp(mtime, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")))
    print(len(best), "modules ->", OUT.name)


if __name__ == "__main__":
    main()
