"""Reach scan: evaluate rules of registry.RULES on every none/exists row of today's instances.csv.

python run.py <workers> <cap seconds> [rule ...]; a rule `X.s<i>of<N>` runs rule X on rows i mod N (a shard)
As scratch/coverage/run.py, writing to reach/matrix/<rule>.tsv (id, status, KILL|TIMEOUT|ERR, cert excerpt),
ended by '#done <seconds>'; a finished rule is skipped. A row over the cap is recorded TIMEOUT and skipped.
"""
import csv
import ctypes
import multiprocessing as mp
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", "..", ".."))
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
OUT = os.path.join(HERE, "matrix")
BELOW_NORMAL = 0x4000
STATUSES = ("none", "exists")


def low_priority():
    try:
        k = ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(), BELOW_NORMAL)
    except Exception:
        pass


def rows():
    out = []
    for r in csv.DictReader(open(os.path.join(ROOT, "instances.csv"), encoding="utf-8")):
        if r["status"] in STATUSES:
            m = KEY.fullmatch(r["key"])
            out.append((r["id"], r["status"], r["key"], int(m[1]), int(m[2]), int(m[3]),
                        [int(x) for x in m[4].split(",")]))
    return out


def worker(rule, start, idx, t0):
    low_priority()
    sys.dont_write_bytecode = True
    sys.path.insert(0, HERE)
    import registry
    base, shard = (rule.split(".s") + [None])[:2]
    fn = registry.FN[base]
    i0, N = (int(x) for x in shard.split("of")) if shard else (0, 1)
    R = rows()
    with open(os.path.join(OUT, f"{rule}.tsv"), "a", encoding="utf-8") as f:
        for i in range(start, len(R)):
            if i % N != i0:
                continue
            rid, st, key, v, k, lam, ms = R[i]
            t0.value = time.time()
            idx.value = i
            try:
                c = fn(v, k, lam, ms, key)
                res = ("KILL", str(c)[:120].replace("\t", " ").replace("\n", " ")) if c else None
            except Exception as e:  # noqa: BLE001
                res = ("ERR", repr(e)[:120].replace("\t", " ").replace("\n", " "))
            if res:
                f.write(f"{rid}\t{st}\t{res[0]}\t{res[1]}\n")
                f.flush()
    idx.value = len(R)


def main():
    W, cap = int(sys.argv[1]), float(sys.argv[2])
    sys.dont_write_bytecode = True
    sys.path.insert(0, HERE)
    import registry
    wanted = sys.argv[3:] or list(registry.FN)
    os.makedirs(OUT, exist_ok=True)
    R = rows()
    queue = []
    for rule in wanted:
        path = os.path.join(OUT, f"{rule}.tsv")
        if os.path.exists(path) and "#done" in open(path, encoding="utf-8").read():
            continue
        open(path, "w").close()
        queue.append((rule, 0))
    procs, began = {}, {}
    t_start = time.time()
    while queue or procs:
        while queue and len(procs) < W:
            rule, start = queue.pop(0)
            began.setdefault(rule, time.time())
            idx, t0 = mp.Value("q", start), mp.Value("d", time.time())
            p = mp.Process(target=worker, args=(rule, start, idx, t0), daemon=True)
            p.start()
            procs[rule] = (p, idx, t0)
        time.sleep(0.5)
        now = time.time()
        for rule, (p, idx, t0) in list(procs.items()):
            if not p.is_alive():
                procs.pop(rule)
                if idx.value < len(R):
                    i = idx.value
                    with open(os.path.join(OUT, f"{rule}.tsv"), "a", encoding="utf-8") as f:
                        f.write(f"{R[i][0]}\t{R[i][1]}\tERR\tworker died\n")
                    queue.insert(0, (rule, i + 1))
                else:
                    with open(os.path.join(OUT, f"{rule}.tsv"), "a", encoding="utf-8") as f:
                        f.write(f"#done {now - began[rule]:.0f}\n")
                    print(f"{now - t_start:8.0f}s done {rule} ({now - began[rule]:.0f}s)", flush=True)
            elif now - t0.value > cap:
                i = idx.value
                p.kill()
                p.join()
                procs.pop(rule)
                with open(os.path.join(OUT, f"{rule}.tsv"), "a", encoding="utf-8") as f:
                    f.write(f"{R[i][0]}\t{R[i][1]}\tTIMEOUT\t\n")
                queue.insert(0, (rule, i + 1))


if __name__ == "__main__":
    main()
