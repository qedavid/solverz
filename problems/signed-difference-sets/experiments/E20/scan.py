"""Run the validated reach-scan rules (papers/P2/data/reach-scan/registry.py, imported unchanged) on a target's rows.

python scan.py <target dir> <workers> <cap seconds> [rule ...]
Input <target>/rows.tsv: id, key SDS(v,k,lam,[ms]), status (exists | open | none); rows run in file order
(make_rows puts `exists` first, so a rule that fires on an existing entry is stopped before it reports any hit).
Output <target>/out/<rule>.tsv: id, status, KILL|TIMEOUT|ERR|STOP, excerpt; '#at <i>' every 100 rows (resume point),
'#done <s>' at the end. A KILL on an `exists` row writes STOP and ends that rule for this target.
Resume: a rule file without '#done' or '#stop' restarts after its last '#at' / recorded row.
"""
import ctypes
import multiprocessing as mp
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PROB = os.path.abspath(os.path.join(HERE, "..", ".."))  # E20 copy: was ../../.. from scratch/crosstables2/stage2
SCAN = os.path.join(PROB, "papers", "P2", "data", "reach-scan")
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
BELOW_NORMAL = 0x4000
EXISTS = "exists"
MARK_EVERY = 100


def low_priority():
    try:
        ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), BELOW_NORMAL)
    except Exception:  # noqa: BLE001
        pass


MEM_CAP_MB = 2500  # a worker above this is killed like a time-out (tag MEM)


class _PMC(ctypes.Structure):
    _fields_ = [("cb", ctypes.c_ulong), ("PageFaultCount", ctypes.c_ulong)] + \
        [(n, ctypes.c_size_t) for n in ("PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage",
                                        "QuotaPagedPoolUsage", "QuotaPeakNonPagedPoolUsage",
                                        "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage")]


def private_mb(pid):
    """Committed memory of a process in MB (0 if unknown)."""
    try:
        h = ctypes.windll.kernel32.OpenProcess(0x1000 | 0x0010, False, pid)
        c = _PMC()
        c.cb = ctypes.sizeof(c)
        ok = ctypes.windll.psapi.GetProcessMemoryInfo(h, ctypes.byref(c), c.cb)
        ctypes.windll.kernel32.CloseHandle(h)
        return c.PagefileUsage / 2 ** 20 if ok else 0
    except Exception:  # noqa: BLE001
        return 0


def rows(target):
    out = []
    for line in open(os.path.join(target, "rows.tsv"), encoding="utf-8"):
        if line.startswith("id\t") or not line.strip():
            continue
        rid, key, st = line.rstrip("\n").split("\t")[:3]
        m = KEY.fullmatch(key)
        out.append((rid, st, key, int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]))
    return out


def registry():
    sys.dont_write_bytecode = True
    sys.path.insert(0, SCAN)
    import registry as reg  # noqa: PLC0415
    return reg


def worker(target, rule, start, idx, t0):
    low_priority()
    fn = registry().FN[rule]
    R = rows(target)
    with open(os.path.join(target, "out", f"{rule}.tsv"), "a", encoding="utf-8") as f:
        for i in range(start, len(R)):
            rid, st, key, v, k, lam, ms = R[i]
            t0.value, idx.value = time.time(), i
            if i % MARK_EVERY == 0:
                f.write(f"#at {i}\n")
                f.flush()
            try:
                c = fn(v, k, lam, ms, key)
                res = ("KILL", str(c)[:160]) if c else None
            except Exception as e:  # noqa: BLE001
                res = ("ERR", repr(e)[:160])
            if res:
                tag = "STOP" if res[0] == "KILL" and st == EXISTS else res[0]
                f.write(f"{rid}\t{st}\t{tag}\t{res[1].replace(chr(9), ' ').replace(chr(10), ' ')}\n")
                f.flush()
                if tag == "STOP":
                    f.write("#stop\n")
                    idx.value = -1
                    return
    idx.value = len(R)


def resume_point(path, R):
    """Row index to restart from, or None when the rule is finished."""
    if not os.path.exists(path):
        return 0
    txt = open(path, encoding="utf-8").read()
    if "#done" in txt or "#stop" in txt:
        return None
    pos = {r[0]: i for i, r in enumerate(R)}
    best = 0
    for line in txt.splitlines():
        if line.startswith("#at "):
            best = max(best, int(line.split()[1]))
        elif line and not line.startswith("#"):
            best = max(best, pos.get(line.split("\t")[0], -1) + 1)
    return best


def main():
    target = os.path.abspath(sys.argv[1])
    W, cap = int(sys.argv[2]), float(sys.argv[3])
    reg = registry()
    wanted = sys.argv[4:] or list(reg.FN)
    os.makedirs(os.path.join(target, "out"), exist_ok=True)
    R = rows(target)
    queue = []
    for rule in wanted:
        s = resume_point(os.path.join(target, "out", f"{rule}.tsv"), R)
        if s is not None:
            queue.append((rule, s))
    procs, began, t_start = {}, {}, time.time()
    while queue or procs:
        while queue and len(procs) < W:
            rule, start = queue.pop(0)
            began.setdefault(rule, time.time())
            idx, t0 = mp.Value("q", start), mp.Value("d", time.time())
            pr = mp.Process(target=worker, args=(target, rule, start, idx, t0), daemon=True)
            pr.start()
            procs[rule] = (pr, idx, t0)
        time.sleep(0.5)
        now = time.time()
        for rule, (pr, idx, t0) in list(procs.items()):
            path = os.path.join(target, "out", f"{rule}.tsv")
            if not pr.is_alive():
                procs.pop(rule)
                if idx.value == -1:
                    print(f"{now - t_start:8.0f}s STOP {rule}", flush=True)
                elif idx.value < len(R):
                    with open(path, "a", encoding="utf-8") as f:
                        f.write(f"{R[idx.value][0]}\t{R[idx.value][1]}\tERR\tworker died\n")
                    queue.insert(0, (rule, idx.value + 1))
                else:
                    with open(path, "a", encoding="utf-8") as f:
                        f.write(f"#done {now - began[rule]:.0f}\n")
                    print(f"{now - t_start:8.0f}s done {rule}", flush=True)
            elif now - t0.value > cap or private_mb(pr.pid) > MEM_CAP_MB:
                i = idx.value
                tag = "TIMEOUT" if now - t0.value > cap else "MEM"
                pr.kill()
                pr.join()
                procs.pop(rule)
                with open(path, "a", encoding="utf-8") as f:
                    f.write(f"{R[i][0]}\t{R[i][1]}\t{tag}\t\n")
                queue.insert(0, (rule, i + 1))


if __name__ == "__main__":
    main()
