"""E40: line tomography level by level on a quotient Z_(p^a) x Z_p (`solver/src/bin/x_tomo_cyc.rs`), on every open case.

Usage (from the problem folder; the binary built with `cargo build --release --bin x_tomo_cyc`):
  python experiments/E40/e40.py validate <instances.csv> <x_tomo_cyc.exe> <work dir>
  python experiments/E40/e40.py run <instances.csv> <x_tomo_cyc.exe> <work dir>
A pair (case, p, a) is a case and a prime p whose Sylow p-subgroup has rank >= 2 and exponent p^a with a >= 2; the
binary runs levels l = 1..a, so the largest a covers every Z_(p^l) x Z_p. Each pair runs in its own process, below normal
priority, under a time cap. `validate` runs (1) the pairs of the cases with a set (expected: no KILL) and (2) the 38
pairs of `e8kill.ref`, settled cases the exploration of 2026-11-10 killed (expected: the same KILL at the same level).
`run` runs the pairs of the open cases. Each writes `<name>.tsv` here: id, p, a, verdict (FOUND, KILL, CUT, TIMEOUT,
ERROR), level (of a KILL or CUT), seconds, levels (the binary's per-level counts).
"""
import csv
import ctypes
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).parent
BELOW_NORMAL = 0x00004000  # Windows process priority class
WORKERS = 4  # beside E39's 8 threads: 2 threads stay free
TIME_CAP_S = 60
MAX_VEC_NODES = "2e6"  # node cap of each cyclic-quotient list
MAX_OUT = "max_out=100000"  # cap on the vectors kept per level
FREE_GB_TO_START = 6.0  # a pair starts only with this much RAM free (4 GB reserve + its own peak)
KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")
FIELDS = ("id", "p", "a", "verdict", "level", "seconds", "levels")
OPEN, EXISTS = "open", "exists"


class MemoryStatus(ctypes.Structure):
    _fields_ = [("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong), ("ullTotalPhys", ctypes.c_ulonglong),
                ("ullAvailPhys", ctypes.c_ulonglong), ("ullTotalPageFile", ctypes.c_ulonglong),
                ("ullAvailPageFile", ctypes.c_ulonglong), ("ullTotalVirtual", ctypes.c_ulonglong),
                ("ullAvailVirtual", ctypes.c_ulonglong), ("ullAvailExtendedVirtual", ctypes.c_ulonglong)]


def free_gb() -> float:
    m = MemoryStatus()
    m.dwLength = ctypes.sizeof(MemoryStatus)
    ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m))
    return m.ullAvailPhys / 2**30


def primes(n: int) -> list[int]:
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    return out + [n] if n > 1 else out


def pairs(rows: list[dict], status: str) -> list[tuple[str, int, int]]:
    out = []
    for r in rows:
        if r["status"] != status:
            continue
        m = KEY.match(r["key"])
        v, shape = int(m[1]), [int(x) for x in m[4].split(",")]
        for p in primes(v):
            es = []
            for x in shape:
                e = 0
                while x % p == 0:
                    x //= p
                    e += 1
                if e:
                    es.append(e)
            if len(es) >= 2 and max(es) >= 2:
                out.append((r["id"], p, max(es)))
    return out


def one(exe: str, instances: Path, work: Path, pair: tuple[str, int, int]) -> dict:
    i, p, a = pair
    while free_gb() < FREE_GB_TO_START:
        time.sleep(5)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        ids, out = Path(tmp) / "ids.txt", Path(tmp) / "out.txt"
        ids.write_text(f"{i} {p} {a}\n", encoding="utf-8")
        t0 = time.monotonic()
        row = {"id": i, "p": p, "a": a, "level": "", "levels": ""}
        try:
            r = subprocess.run([exe, str(instances), str(ids), "1", MAX_VEC_NODES, str(out), MAX_OUT],
                               capture_output=True, text=True, timeout=TIME_CAP_S, creationflags=BELOW_NORMAL)
        except subprocess.TimeoutExpired:
            return row | {"verdict": "TIMEOUT", "seconds": f"{time.monotonic() - t0:.1f}"}
        seconds = f"{time.monotonic() - t0:.1f}"
        line = r.stdout.strip()
        if r.returncode != 0 or not line:
            return row | {"verdict": "ERROR", "seconds": seconds, "levels": (r.stderr.strip().splitlines() or [""])[-1]}
        levels = re.search(r"\[(.*)\]", line)
        m = re.search(r"\b(FOUND|KILL|CUT)\b(?: at l=(\d+))?", line)
        return row | {"verdict": m[1], "level": m[2] or "", "seconds": seconds, "levels": levels[1] if levels else line}


def run_all(exe: str, instances: Path, work: Path, todo: list[tuple[str, int, int]], name: str) -> list[dict]:
    """Runs the pairs not yet in `<name>.tsv` and appends each result as it comes (a restart resumes)."""
    path = HERE / f"{name}.tsv"
    done = []
    if path.exists():
        with path.open(encoding="utf-8") as f:
            done = list(csv.DictReader(f, delimiter="\t"))
    seen = {(r["id"], int(r["p"]), int(r["a"])) for r in done}
    rest = [t for t in todo if t not in seen]
    new = not path.exists()
    with path.open("a", encoding="utf-8", newline="") as f, ThreadPoolExecutor(WORKERS) as pool:
        w = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n")
        if new:
            w.writeheader()
        for res in pool.map(lambda t: one(exe, instances, work, t), rest):
            w.writerow(res)
            f.flush()
            done.append(res)
    return done


def tally(rows: list[dict]) -> str:
    keys = sorted({(r["verdict"], r["level"]) for r in rows})
    return ", ".join(f"{v}{' l=' + l if l else ''}: {sum((r['verdict'], r['level']) == (v, l) for r in rows)}"
                     for v, l in keys)


def main() -> None:
    mode, instances, exe, work = sys.argv[1], Path(sys.argv[2]).resolve(), str(Path(sys.argv[3]).resolve()), Path(sys.argv[4])
    work.mkdir(parents=True, exist_ok=True)
    with instances.open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    if mode == "validate":
        got = run_all(exe, instances, work, pairs(rows, EXISTS), "validate-exists")
        print(f"cases with a set: {len(got)} pairs ({len({r['id'] for r in got})} cases): {tally(got)}")
        assert not any(r["verdict"] == "KILL" for r in got), "a case with a set killed"
        ref = {}
        for line in (HERE / "e8kill.ref").read_text(encoding="utf-8").splitlines():
            f = line.split()
            ref[(f[0], int(f[2][2:]), int(f[3][2:]))] = re.search(r"KILL at l=(\d+)", line)[1]
        got = run_all(exe, instances, work, list(ref), "validate-e8kill")
        same = sum(r["verdict"] == "KILL" and r["level"] == ref[(r["id"], int(r["p"]), int(r["a"]))] for r in got)
        print(f"reference kills: {len(ref)}, reproduced (same level): {same}; {tally(got)}")
    elif mode == "run":
        todo = pairs(rows, OPEN)
        got = run_all(exe, instances, work, todo, "tomography")
        print(f"open cases: {sum(r['status'] == OPEN for r in rows)}, pairs: {len(todo)} "
              f"({len({t[0] for t in todo})} cases): {tally(got)}")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
