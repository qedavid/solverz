"""A guarded executor for the reach-scan deciders (registry.FN): the night runs of E26, E27 and E28 (2026-12-01).

python pool.py <queue dir>

The queue dir holds task files `<prio>_<name>.tsv` (several may share one out file, and its skip rule): a first line `#out=<path> cap_s=<s> cap_mb=<MB> free_mb=<MB>
max_workers=<n>`, then one task per line: rule, id, key, skip_if (comma-separated rules or -). A task is done once its
(rule, id) is in the out file; it is skipped (verdict SKIP) when one of its skip_if rules has a KILL on that id in the
same out file. New task files are picked up while it runs; `control.txt` (workers=<n> q2=<n>, and optionally
max_<task file stem>=<n>) is re-read every few seconds; a file `stop` ends it after the running tasks.

Guards: persistent worker processes at below-normal priority; a task starts only when at least free_mb of RAM is
available (else it waits); a task over cap_s seconds or cap_mb private bytes is killed (verdict TIMEOUT or RAM:
"capped"); when the machine's available RAM drops under PANIC_MB the largest running task is killed (verdict SYSRAM);
at most q2 tasks of rule C91Q2 at a time. Out lines: rule, id, verdict (K, -, ERR, TIMEOUT, RAM, SYSRAM, SKIP), note,
seconds, peak MB.
"""
import ctypes
import glob
import multiprocessing as mp
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PROB = os.path.abspath(os.path.join(HERE, "..", ".."))
SCAN = os.path.join(PROB, "papers", "P2", "data", "reach-scan")
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
BELOW_NORMAL = 0x4000
MB = 2 ** 20
PANIC_MB = 2500  # machine-wide: below this available RAM the largest running task is killed
RECYCLE_MB = 1500  # a worker that keeps more than this after a task is replaced
Q2 = "C91Q2"
KILL, NO = "K", "-"
POLL = 0.25


def low_priority():
    try:
        k = ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(), BELOW_NORMAL)
    except Exception:  # noqa: BLE001
        pass


class _Mem(ctypes.Structure):
    _fields_ = [("length", ctypes.c_ulong), ("load", ctypes.c_ulong), ("total", ctypes.c_ulonglong),
                ("avail", ctypes.c_ulonglong), ("tpage", ctypes.c_ulonglong), ("apage", ctypes.c_ulonglong),
                ("tvirt", ctypes.c_ulonglong), ("avirt", ctypes.c_ulonglong), ("aext", ctypes.c_ulonglong)]


class _Counters(ctypes.Structure):
    _fields_ = [("cb", ctypes.c_ulong), ("faults", ctypes.c_ulong)] + \
               [(n, ctypes.c_size_t) for n in ("peak_ws", "ws", "qpp", "qp", "qnpp", "qnp", "pagefile", "peak_pagefile")]


def avail_mb():
    m = _Mem()
    m.length = ctypes.sizeof(_Mem)
    ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m))
    return m.avail // MB


def proc_mb(pid):
    """Private bytes of a process in MB (0 if it cannot be read)."""
    k = ctypes.windll.kernel32
    h = k.OpenProcess(0x0410, False, pid)
    if not h:
        return 0
    c = _Counters()
    c.cb = ctypes.sizeof(_Counters)
    ok = ctypes.windll.psapi.GetProcessMemoryInfo(h, ctypes.byref(c), c.cb)
    k.CloseHandle(h)
    return c.pagefile // MB if ok else 0


def parse(key):
    m = KEY.fullmatch(key)
    return int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]


def worker(conn):
    low_priority()
    sys.dont_write_bytecode = True
    sys.path.insert(0, SCAN)
    import registry
    assert registry.IMPORT_ERROR is None, registry.IMPORT_ERROR
    while True:
        msg = conn.recv()
        if msg is None:
            return
        rule, rid, key = msg
        v, k, lam, ms = parse(key)
        t0 = time.time()
        try:
            c = registry.FN[rule](v, k, lam, ms, key)
            res = (KILL, str(c)[:120]) if c else (NO, "")
        except Exception as e:  # noqa: BLE001
            res = ("ERR", repr(e)[:120])
        conn.send((res[0], res[1].replace("\t", " ").replace("\n", " "), round(time.time() - t0, 2)))


class Slot:
    def __init__(self):
        self.parent, child = mp.Pipe()
        self.proc = mp.Process(target=worker, args=(child,), daemon=True)
        self.proc.start()
        self.task = None  # (file, rule, id, key)
        self.t0 = 0.0
        self.peak = 0

    def kill(self):
        self.proc.kill()
        self.proc.join()


SHARED = {}


class TaskFile:
    def __init__(self, path):
        self.path = path
        head = open(path, encoding="utf-8").readline().lstrip("#").split()
        opts = dict(x.split("=", 1) for x in head)
        self.out = opts["out"] if os.path.isabs(opts["out"]) else os.path.join(PROB, opts["out"])
        self.cap_s, self.cap_mb = float(opts["cap_s"]), int(opts["cap_mb"])
        self.free_mb, self.max_workers = int(opts["free_mb"]), int(opts.get("max_workers", 99))
        self.tasks = []
        for ln in open(path, encoding="utf-8").read().splitlines()[1:]:
            if ln.strip():
                rule, rid, key, skip = ln.split("\t")
                self.tasks.append((rule, rid, key, [] if skip == "-" else skip.split(",")))
        # task files with the same out file share their results (one reader per out file)
        first = self.out not in SHARED
        self.res = SHARED.setdefault(self.out, {})
        if not first:
            pass
        elif os.path.exists(self.out):
            for ln in open(self.out, encoding="utf-8"):
                f = ln.rstrip("\n").split("\t")
                if len(f) >= 3 and f[0] != "rule":
                    self.res[(f[0], f[1])] = f[2]
        else:
            os.makedirs(os.path.dirname(self.out), exist_ok=True)
            open(self.out, "w", encoding="utf-8").write("rule\tid\tverdict\tnote\tseconds\tpeak_mb\n")
        self.pos = 0
        self.running = 0

    def write(self, rule, rid, vd, note, sec, peak):
        self.res[(rule, rid)] = vd
        with open(self.out, "a", encoding="utf-8") as f:
            f.write(f"{rule}\t{rid}\t{vd}\t{note}\t{sec}\t{peak}\n")


def read_control(qdir):
    c = {"workers": 3, "q2": 2}
    p = os.path.join(qdir, "control.txt")
    if os.path.exists(p):
        for x in open(p, encoding="utf-8").read().split():
            a, b = x.split("=")
            c[a] = int(b)
    return c


def main():
    qdir = os.path.abspath(sys.argv[1])
    low_priority()
    files, slots = {}, []
    log = open(os.path.join(qdir, "pool.log"), "a", encoding="utf-8")

    def say(s):
        log.write(time.strftime("%Y-%m-%d %H:%M:%S ") + s + "\n")
        log.flush()

    say("start")
    last_scan, ctl, waiting_since = 0.0, read_control(qdir), None
    while True:
        now = time.time()
        if now - last_scan > 5:
            last_scan = now
            ctl = read_control(qdir)
            for p in sorted(glob.glob(os.path.join(qdir, "[0-9]*_*.tsv"))):
                if p not in files:
                    files[p] = TaskFile(p)
                    say(f"loaded {os.path.basename(p)}: {len(files[p].tasks)} tasks")
        stopping = os.path.exists(os.path.join(qdir, "stop"))
        # collect results, enforce caps
        avail = avail_mb()
        for s in list(slots):
            if s.task is None:
                continue
            tf, rule, rid, key = s.task
            if s.parent.poll():
                try:
                    vd, note, sec = s.parent.recv()
                except EOFError:
                    vd, note, sec = "ERR", "worker died", round(now - s.t0, 2)
                tf.write(rule, rid, vd, note, sec, s.peak)
                tf.running -= 1
                s.task = None
                if proc_mb(s.proc.pid) > RECYCLE_MB:
                    s.parent.send(None)
                    s.proc.join(5)
                    if s.proc.is_alive():
                        s.kill()
                    slots.remove(s)
                continue
            ram = proc_mb(s.proc.pid) if s.proc.is_alive() else 0
            s.peak = max(s.peak, ram)
            vd = None
            if not s.proc.is_alive():
                vd, note = "ERR", "worker died"
            elif ram > tf.cap_mb:
                vd, note = "RAM", f"over {tf.cap_mb} MB"
            elif now - s.t0 > tf.cap_s:
                vd, note = "TIMEOUT", f"over {tf.cap_s:.0f} s"
            if vd:
                s.kill()
                tf.write(rule, rid, vd, note, round(now - s.t0, 2), s.peak)
                tf.running -= 1
                slots.remove(s)
        if avail < PANIC_MB:
            busy = [s for s in slots if s.task]
            if busy:
                s = max(busy, key=lambda x: proc_mb(x.proc.pid))
                tf, rule, rid, key = s.task
                s.kill()
                tf.write(rule, rid, "SYSRAM", f"machine had {avail} MB free", round(now - s.t0, 2), s.peak)
                tf.running -= 1
                slots.remove(s)
                say(f"panic: killed {rule} {rid} at {avail} MB available")
        # start tasks
        busy = sum(1 for s in slots if s.task)
        q2 = sum(1 for s in slots if s.task and s.task[1] == Q2)
        started = True
        while not stopping and started and busy < ctl["workers"]:
            started = False
            for p in sorted(files):
                tf = files[p]
                # control.txt may override a file's max_workers: max_<file stem>=<n>
                if tf.running >= ctl.get("max_" + os.path.splitext(os.path.basename(p))[0], tf.max_workers):
                    continue
                while tf.pos < len(tf.tasks):
                    rule, rid, key, skip = tf.tasks[tf.pos]
                    if (rule, rid) in tf.res:
                        tf.pos += 1
                        continue
                    if any(tf.res.get((r, rid)) == KILL for r in skip):
                        tf.write(rule, rid, "SKIP", "another criterion already kills it", 0, 0)
                        tf.pos += 1
                        continue
                    break
                if tf.pos >= len(tf.tasks):
                    continue
                rule, rid, key, skip = tf.tasks[tf.pos]
                if rule == Q2 and q2 >= ctl["q2"]:
                    # look further in this file for a non-Q2 task
                    j = next((j for j in range(tf.pos + 1, min(len(tf.tasks), tf.pos + 400))
                              if tf.tasks[j][0] != Q2 and (tf.tasks[j][0], tf.tasks[j][1]) not in tf.res), None)
                    if j is None:
                        continue
                    tf.tasks.insert(tf.pos, tf.tasks.pop(j))
                    rule, rid, key, skip = tf.tasks[tf.pos]
                if avail_mb() < tf.free_mb:  # this file waits; a file with a lower cap may still start
                    if waiting_since is None:
                        waiting_since = now
                        say(f"waiting for RAM: {avail_mb()} MB available, {tf.free_mb} needed")
                    continue
                if waiting_since is not None:
                    say(f"RAM ok after {now - waiting_since:.0f} s")
                    waiting_since = None
                s = next((s for s in slots if s.task is None), None)
                if s is None:
                    s = Slot()
                    slots.append(s)
                s.parent.send((rule, rid, key))
                s.task, s.t0, s.peak = (tf, rule, rid, key), time.time(), 0
                tf.pos += 1
                tf.running += 1
                busy += 1
                q2 += rule == Q2
                started = True
                break
        # idle workers beyond the limit are released
        idle = [s for s in slots if s.task is None]
        for s in idle[max(0, ctl["workers"] - busy):]:
            s.parent.send(None)
            s.proc.join(5)
            slots.remove(s)
        all_done = all(tf.pos >= len(tf.tasks) and tf.running == 0 for tf in files.values())
        if (stopping or (all_done and os.path.exists(os.path.join(qdir, "exit-when-done")))) and not any(
                s.task for s in slots):
            say("stop")
            for s in slots:
                s.parent.send(None)
            return
        time.sleep(POLL)


if __name__ == "__main__":
    main()
