"""Run the validated reach-scan rules (papers/P2/data/reach-scan/registry.py, imported unchanged) on today's OPEN rows.

python rules_open.py <workers> <cap seconds> [rule ...]  ->  rules_open/<rule>.tsv (id, KILL|TIMEOUT|ERR, excerpt), '#done <s>'.
A finished rule is skipped; delete its file to rerun. Same driver as reach-scan/run.py, only the row filter differs.
"""
import csv
import ctypes
import multiprocessing as mp
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PROB = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
SCAN = os.path.join(PROB, "papers", "P2", "data", "reach-scan")
OUT = os.path.join(HERE, "rules_open")
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
STATUS_OPEN = "open"
BELOW_NORMAL = 0x4000


def low_priority():
    try:
        ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), BELOW_NORMAL)
    except Exception:  # noqa: BLE001
        pass


def rows():
    out = []
    for r in csv.DictReader(open(os.path.join(PROB, "instances.csv"), encoding="utf-8")):
        if r["status"] == STATUS_OPEN:
            m = KEY.fullmatch(r["key"])
            out.append((r["id"], r["key"], int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]))
    return out


def registry():
    sys.dont_write_bytecode = True
    sys.path.insert(0, SCAN)
    import registry as reg  # noqa: PLC0415
    return reg


def worker(rule, start, idx, t0):
    low_priority()
    fn = registry().FN[rule]
    R = rows()
    with open(os.path.join(OUT, f"{rule}.tsv"), "a", encoding="utf-8") as f:
        for i in range(start, len(R)):
            rid, key, v, k, lam, ms = R[i]
            t0.value, idx.value = time.time(), i
            try:
                c = fn(v, k, lam, ms, key)
                res = ("KILL", str(c)[:120]) if c else None
            except Exception as e:  # noqa: BLE001
                res = ("ERR", repr(e)[:120])
            if res:
                f.write(f"{rid}\t{res[0]}\t{res[1].replace(chr(9), ' ').replace(chr(10), ' ')}\n")
                f.flush()
    idx.value = len(R)


def main():
    W, cap = int(sys.argv[1]), float(sys.argv[2])
    reg = registry()
    wanted = sys.argv[3:] or list(reg.FN)
    os.makedirs(OUT, exist_ok=True)
    R = rows()
    queue = []
    for rule in wanted:
        p = os.path.join(OUT, f"{rule}.tsv")
        if os.path.exists(p) and "#done" in open(p, encoding="utf-8").read():
            continue
        open(p, "w").close()
        queue.append((rule, 0))
    procs, began, t_start = {}, {}, time.time()
    while queue or procs:
        while queue and len(procs) < W:
            rule, start = queue.pop(0)
            began.setdefault(rule, time.time())
            idx, t0 = mp.Value("q", start), mp.Value("d", time.time())
            pr = mp.Process(target=worker, args=(rule, start, idx, t0), daemon=True)
            pr.start()
            procs[rule] = (pr, idx, t0)
        time.sleep(0.5)
        now = time.time()
        for rule, (pr, idx, t0) in list(procs.items()):
            path = os.path.join(OUT, f"{rule}.tsv")
            if not pr.is_alive():
                procs.pop(rule)
                if idx.value < len(R):
                    with open(path, "a", encoding="utf-8") as f:
                        f.write(f"{R[idx.value][0]}\tERR\tworker died\n")
                    queue.insert(0, (rule, idx.value + 1))
                else:
                    with open(path, "a", encoding="utf-8") as f:
                        f.write(f"#done {now - began[rule]:.0f}\n")
                    print(f"{now - t_start:8.0f}s done {rule}", flush=True)
            elif now - t0.value > cap:
                i = idx.value
                pr.kill()
                pr.join()
                procs.pop(rule)
                with open(path, "a", encoding="utf-8") as f:
                    f.write(f"{R[i][0]}\tTIMEOUT\t\n")
                queue.insert(0, (rule, i + 1))


if __name__ == "__main__":
    main()
