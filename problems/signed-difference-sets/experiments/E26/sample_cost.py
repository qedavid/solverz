"""Cost sample for completing E26 (the night item): time and peak RAM of the unfinished rules on random cases.

python sample_cost.py [per-rule sample size, default 40] -> cost.tsv (E27's executor: one worker, 300 s and 2 GB per
case, 8 GB kept free), cost.out (per rule: cases, median and mean seconds, timeouts, RAM kills, peak MB; the estimate
for all remaining cases at that mean). Seeded, so the same cases each run.
"""
import os
import random
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "E27"))
import examples as ex  # noqa: E402

SEED = 20261201
# rule -> (first v not scanned: the cases above it remain)
REMAINING_FROM = {"RuleT": 111, "C91S": 243, "C26halfOrb": 486, "C91Q2": 0}


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rows = [r for r in ex.table() if r["status"] == "none"]
    rng = random.Random(SEED)
    tasks, pools = [], {}
    for rule, v0 in REMAINING_FROM.items():
        pool = [r for r in rows if ex.parse(r["key"])[0] >= v0]
        pools[rule] = len(pool)
        tasks += [(rule, r["id"], r["key"]) for r in rng.sample(pool, min(n, len(pool)))]
    ex.OUT = os.path.join(HERE, "cost.tsv")
    ex.CAP = 300
    ex.CASE_RAM_CAP = 2 * ex.GB  # a sample: a case over 2 GB counts as a RAM kill (the night run allows more)
    res = ex.run_tasks(tasks)
    lines = ["rule\tremaining none cases\tsampled\tmedian s\tmean s\ttimeouts\tRAM kills\tmax peak MB\test. hours (1 process)"]
    for rule in REMAINING_FROM:
        xs = [res[(t[0], t[1])] for t in tasks if t[0] == rule and (t[0], t[1]) in res]
        secs = [float(x[2]) for x in xs if x[2]]
        peaks = [int(x[1].rsplit("[peak ", 1)[1].split()[0]) for x in xs if "[peak " in x[1]]
        mean = statistics.mean(secs) if secs else 0.0
        lines.append(f"{rule}\t{pools[rule]}\t{len(xs)}\t{statistics.median(secs) if secs else 0:.1f}\t{mean:.1f}\t"
                     f"{sum(x[0] == 'TIMEOUT' for x in xs)}\t{sum(x[0] == 'RAM' for x in xs)}\t{max(peaks, default=0)}\t"
                     f"{pools[rule] * mean / 3600:.0f}")
    open(os.path.join(HERE, "cost.out"), "w", encoding="utf-8").write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    ex.low_priority()
    main()
