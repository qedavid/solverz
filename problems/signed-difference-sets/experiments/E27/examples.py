"""E27: the "only this criterion" and "smallest such case" claims of P2's examples, with the rules the reach scan (E26)
left incomplete run on the cases those claims need.

python examples.py validate   Q2's controls (its own Lean rows, every exists row with v <= VAL_MAX_V)
python examples.py run        the eight examples -> examples.tsv (one line per (case, rule) run) and the verdicts

A rule's verdict on a case comes from the scan's matrix where it is complete there: a KILL line, or no line on a row the
scan finished. It is unknown when the row is new since the scan's table, the rule timed out or hit its node cap there,
the row lies beyond the rule's scanned prefix, or the rule was not scanned (C91Q2). Unknown verdicts are run here,
one process per (case, rule), below-normal priority, at most WORKERS at a time, CAP seconds each.
"""
import csv
import ctypes
import math
import multiprocessing as mp
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PROB = os.path.abspath(os.path.join(HERE, "..", ".."))
SCAN = os.path.join(PROB, "papers", "P2", "data", "reach-scan")
sys.path.insert(0, SCAN)
import analyze  # noqa: E402

KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
SCAN_TABLE = "9c13ce0e31028131a6d3ccd2615980655ab17a34"  # instances.csv as the scan read it (sieve.py's SCAN_TABLE)
WORKERS, CAP = 1, 600  # one worker while the user works (coordinator, 2026-12-01)
GB = 2 ** 30
CASE_RAM_CAP = 4 * GB  # a case over this is killed: verdict RAM, a night item
KEEP_FREE = 8 * GB  # never start a case unless KEEP_FREE + CASE_RAM_CAP are available
VAL_MAX_V = 300
BELOW_NORMAL = 0x4000
KILL, NO, UNKNOWN = "K", "-", "?"
NEW_RULES = ("C91Q2",)  # not in the scan at all
# rules of one criterion of Table reach (the rest: one rule, one criterion)
CRIT = {"C22two": "C22", "C72two": "C72", "C91L0": "C91", "C91S": "C91", "C91Q2": "C91", "RuleT79": "RuleT",
        "C26halfOrb": "C26half"}
OUT = os.path.join(HERE, "examples.tsv")


def low_priority():
    try:
        k = ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(), BELOW_NORMAL)
    except Exception:  # noqa: BLE001
        pass


def crit(rule):
    return CRIT.get(rule, rule)


def parse(key):
    m = KEY.fullmatch(key)
    return int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]


def table():
    return [r for r in csv.DictReader(open(os.path.join(PROB, "instances.csv"), encoding="utf-8"))
            if r["status"] in ("none", "exists")]


def scan_ids():
    txt = subprocess.run(["git", "show", f"{SCAN_TABLE}:problems/signed-difference-sets/instances.csv"], cwd=PROB,
                         capture_output=True, text=True, encoding="utf-8", check=True).stdout
    return {r["id"] for r in csv.DictReader(txt.splitlines()) if r["status"] in ("none", "exists")}


def matrix():
    """rule -> (kills, undecided ids, prefix V or None when complete); prefix as analyze.py computes it."""
    import run as scanrun
    R = scanrun.rows()
    pos = {r[0]: i for i, r in enumerate(R)}
    out = {}
    import registry
    for rule in registry.FN:
        if rule in NEW_RULES:
            continue
        d = analyze.load(rule)
        V = None
        if not d["done"]:
            lasts = d["lasts"]
            end = min(pos.get(x, -1) for x in lasts) if lasts and None not in lasts else -1
            V = R[end + 1][3] - 1 if end + 1 < len(R) else R[-1][3]
        out[rule] = (d["kills"] | d["ex"], d["to"] | d["err"], V)
    return out


def verdicts(rows, M, scanned):
    """id -> rule -> K / - / ? from the matrix."""
    import registry
    out = {}
    for r in rows:
        v = parse(r["key"])[0]
        d = {}
        for rule in registry.FN:
            if rule in NEW_RULES or r["id"] not in scanned:
                d[rule] = UNKNOWN
                continue
            kills, und, V = M[rule]
            d[rule] = KILL if r["id"] in kills else UNKNOWN if (r["id"] in und or (V is not None and v > V)) else NO
        out[r["id"]] = d
    return out


def task(args):
    rule, rid, key, q = args
    low_priority()
    sys.dont_write_bytecode = True
    import registry
    v, k, lam, ms = parse(key)
    t0 = time.time()
    try:
        c = registry.FN[rule](v, k, lam, ms, key)
        res = (KILL, str(c)[:100]) if c else (NO, "")
    except Exception as e:  # noqa: BLE001
        res = ("ERR", repr(e)[:100])
    q.put((rule, rid, res[0], res[1], round(time.time() - t0, 1)))


class _Mem(ctypes.Structure):
    _fields_ = [("length", ctypes.c_ulong), ("load", ctypes.c_ulong), ("total", ctypes.c_ulonglong),
                ("avail", ctypes.c_ulonglong), ("tpage", ctypes.c_ulonglong), ("apage", ctypes.c_ulonglong),
                ("tvirt", ctypes.c_ulonglong), ("avirt", ctypes.c_ulonglong), ("aext", ctypes.c_ulonglong)]


class _Counters(ctypes.Structure):
    _fields_ = [("cb", ctypes.c_ulong), ("faults", ctypes.c_ulong)] + \
               [(n, ctypes.c_size_t) for n in ("peak_ws", "ws", "qpp", "qp", "qnpp", "qnp", "pagefile", "peak_pagefile")]


def avail_ram():
    m = _Mem()
    m.length = ctypes.sizeof(_Mem)
    ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m))
    return m.avail


def proc_ram(pid):
    """Private bytes of a process (0 if it cannot be read)."""
    k = ctypes.windll.kernel32
    h = k.OpenProcess(0x0410, False, pid)  # PROCESS_QUERY_INFORMATION | PROCESS_VM_READ
    if not h:
        return 0
    c = _Counters()
    c.cb = ctypes.sizeof(_Counters)
    ok = ctypes.windll.psapi.GetProcessMemoryInfo(h, ctypes.byref(c), c.cb)
    k.CloseHandle(h)
    return c.pagefile if ok else 0


def run_tasks(tasks):
    """[(rule, id, key)] -> {(rule, id): (verdict, note, seconds)}; TIMEOUT after CAP s, RAM over CASE_RAM_CAP.
    Stops (returns what it has) when less than KEEP_FREE + CASE_RAM_CAP is available before a case."""
    done = {}
    if os.path.exists(OUT):
        for ln in open(OUT, encoding="utf-8"):
            f = ln.rstrip("\n").split("\t")
            if len(f) == 5 and f[0] != "rule":
                done[(f[0], f[1])] = (f[2], f[3], f[4])
    todo = [t for t in tasks if (t[0], t[1]) not in done]
    q = mp.Queue()
    live, peak = {}, {}
    new = not os.path.exists(OUT)
    with open(OUT, "a", encoding="utf-8") as f:
        if new:
            f.write("rule\tid\tverdict\tnote\tseconds\n")
        while todo or live:
            while todo and len(live) < WORKERS:
                if avail_ram() < KEEP_FREE + CASE_RAM_CAP:
                    print(f"stopped: {avail_ram() / GB:.1f} GB free", flush=True)
                    todo = []
                    break
                rule, rid, key = todo.pop(0)
                p = mp.Process(target=task, args=((rule, rid, key, q),), daemon=True)
                p.start()
                live[(rule, rid)] = (p, time.time())
            time.sleep(0.2)
            while not q.empty():
                rule, rid, vd, note, sec = q.get()
                note = f"{note} [peak {peak.get((rule, rid), 0) // 2 ** 20} MB]".strip()
                done[(rule, rid)] = (vd, note, str(sec))
                f.write(f"{rule}\t{rid}\t{vd}\t{note}\t{sec}\n")
                f.flush()
            for kk, (p, t0) in list(live.items()):
                ram = proc_ram(p.pid) if p.is_alive() else 0
                peak[kk] = max(peak.get(kk, 0), ram)
                if kk in done:
                    p.join(1)
                    live.pop(kk)
                elif not p.is_alive() and q.empty():
                    live.pop(kk)
                    done[kk] = ("ERR", "process died", "")
                    f.write(f"{kk[0]}\t{kk[1]}\tERR\tprocess died\t\n")
                elif ram > CASE_RAM_CAP or time.time() - t0 > CAP:
                    p.kill()
                    p.join()
                    live.pop(kk)
                    vd = "RAM" if ram > CASE_RAM_CAP else "TIMEOUT"
                    sec = round(time.time() - t0, 1)
                    note = f"over {CASE_RAM_CAP // GB} GB after {sec} s" if vd == "RAM" else ""
                    done[kk] = (vd, note, str(sec))
                    f.write(f"{kk[0]}\t{kk[1]}\t{vd}\t{note}\t{sec}\n")
                    f.flush()
    return done


def by_key(rows, key):
    return next(r for r in rows if r["key"] == key)


def size(r):
    return (parse(r["key"])[0], int(r["id"][1:]))


# example -> (case key, the criterion it is about (rule ids), the claim's kind)
EXAMPLES = [
    ("ex:parity", "SDS(11,9,4,[11])", {"C8"}, "only+smallest"),
    ("ex:complement", "SDS(9,8,1,[3,3])", {"C48"}, "only+smallest"),
    ("ex:halving", "SDS(72,48,12,[72])", {"C26half", "C26halfOrb"}, "only"),
    ("ex:sylow", "SDS(275,126,1,[5,55])", {"C22"}, "smallest"),
    ("ex:cube", "SDS(81,20,1,[3,3,3,3])", {"C96"}, "only"),
    ("ex:ruleP", "SDS(35,15,1,[35])", {"C69"}, "only+smallest"),
    ("ex:ruleR", "SDS(69,64,25,[69])", {"RuleT", "RuleT79"}, "only"),
    ("ex:inertia", None, {"C56"}, "every"),
]
N_CANDIDATES = 8  # for a smallest-claim: the first cases (by v) that only the criterion kills in the matrix


def odd_sylow(key):
    """thm:sylow part 1 (odd p) kills the case (sylowrows.cert restricted to odd primes)."""
    sys.path.insert(0, os.path.join(PROB, "solver"))
    import sylowrows as S
    v, k, lam, ms = parse(key)
    n, T = k - lam, k + lam * (v - 1)
    if n == 0 or T < 0 or math.isqrt(T) ** 2 != T:
        return False
    s = math.isqrt(T)
    for p in S.primes_of(math.gcd(v, n)):
        J = max(S.vp(m, p) for m in ms)
        if p == 2 or J == 0:
            continue
        phi, e, t = (p - 1) * p ** (J - 1), S.vp(n, p), S.vp(v, p)
        q = (e * phi - 2) // (2 * phi) if e * phi >= 2 else -1
        if q >= 0 and s % p ** min(t, q + 1):
            return True
    return False


def others(vd, own):
    return {r for r, x in vd.items() if x == KILL and crit(r) not in {crit(o) for o in own}}


def unknown_others(vd, own):
    return {r for r, x in vd.items() if x == UNKNOWN and crit(r) not in {crit(o) for o in own}}


def killed_by(r, V, name, own):
    if name == "ex:sylow":
        return r["status"] == "none" and odd_sylow(r["key"])
    return r["status"] == "none" and any(V[r["id"]][o] == KILL for o in own)


def plan(rows, V, scanned):
    """The cases each claim needs: the example, and for a smallest-claim the first N_CANDIDATES cases that only the
    criterion kills in the matrix (by v), so that a replacement is at hand if the example fails; for ex:inertia every
    case the criterion kills, and the rows new since the scan (the criterion is unknown there)."""
    need = {}
    for name, key, own, kind in EXAMPLES:
        if kind == "every":
            cases = [r for r in rows if killed_by(r, V, name, own) or
                     (r["status"] == "none" and r["id"] not in scanned)]
        else:
            ex = by_key(rows, key)
            cases = [ex]
            if "smallest" in kind:
                cand = sorted([r for r in rows if r is not ex and killed_by(r, V, name, own)
                               and not others(V[r["id"]], own)], key=size)
                cases += cand[:N_CANDIDATES]
        need[name] = cases
    return need


def main_run():
    rows = table()
    M = matrix()
    V = verdicts(rows, M, scan_ids())
    scanned = scan_ids()
    need = plan(rows, V, scanned)
    tasks = []
    for name, key, own, kind in EXAMPLES:
        for r in need[name]:
            vd = V[r["id"]]
            if kind == "every":  # another killer is all the claim needs; a new row first needs the criterion
                rules = set(own) if r["id"] not in scanned else set()
            elif others(vd, own):
                rules = set()  # another criterion kills it already: the only-claim fails, nothing to run
            else:
                rules = unknown_others(vd, own) | {o for o in own if vd[o] == UNKNOWN}
            for rule in sorted(rules):
                if (rule, r["id"], r["key"]) not in tasks:
                    tasks.append((rule, r["id"], r["key"]))
    print(f"{len(tasks)} (case, rule) runs", flush=True)
    with open(os.path.join(HERE, "tasks.tsv"), "w", encoding="utf-8") as f:
        f.write("".join(f"{a}\t{b}\t{c}\n" for a, b, c in tasks))
    # a fresh process runs them (the workers of this one, which holds the scan's matrix, stalled on Windows)
    subprocess.run([sys.executable, os.path.abspath(__file__), "exec"], check=True)
    res = run_tasks(tasks)
    for (rule, rid), (vd, note, sec) in res.items():
        if rid in V and vd in (KILL, NO):
            V[rid][rule] = vd
    rep = []
    for name, key, own, kind in EXAMPLES:
        rep.append(f"== {name} ({kind}; criterion {sorted(own)})")
        if kind == "every":
            hit = [r for r in need[name] if any(V[r["id"]][o] == KILL for o in own)]
            alone = [r["id"] for r in hit if not others(V[r["id"]], own)]
            rep.append(f"  cases the criterion kills: {len(hit)} (of {len(need[name])} checked, incl. the rows new "
                       f"since the scan); with no other killer: {len(alone)} {alone}")
            continue
        for r in need[name]:
            vd = V[r["id"]]
            mine = {o: vd[o] for o in own}
            oth = sorted(others(vd, own))
            unk = sorted(unknown_others(vd, own))
            rep.append(f"  {r['id']} {r['key']}: own {mine}; other killers {oth or '-'}; still unknown {unk or '-'}")
    open(os.path.join(HERE, "run.out"), "w", encoding="utf-8").write("\n".join(rep) + "\n")
    print("\n".join(rep))


def main_validate():
    """Q2: kills its own Lean rows (RuleQ2Rows) and no exists row with v <= VAL_MAX_V (C91S's modes and subgroups)."""
    rows = table()
    own = [r for r in rows if r["status"] == "none" and "RuleQ2Rows" in r["lean"]]
    ex = [r for r in rows if r["status"] == "exists" and parse(r["key"])[0] <= VAL_MAX_V]
    print(f"Q2 own rows {len(own)}, exists rows v <= {VAL_MAX_V}: {len(ex)}", flush=True)
    global OUT
    OUT = os.path.join(HERE, "validate.tsv")
    res = run_tasks([("C91Q2", r["id"], r["key"]) for r in own + ex])
    own_hit = [r["id"] for r in own if res[("C91Q2", r["id"])][0] == KILL]
    ex_hit = [r["id"] for r in ex if res[("C91Q2", r["id"])][0] == KILL]
    ex_und = [r["id"] for r in ex if res[("C91Q2", r["id"])][0] not in (KILL, NO)]
    rep = [f"Q2 own rows killed: {len(own_hit)} of {len(own)} (missed: {sorted(set(r['id'] for r in own) - set(own_hit))})",
           f"Q2 on exists rows (v <= {VAL_MAX_V}): {len(ex_hit)} killed of {len(ex)} {ex_hit}; undecided {len(ex_und)} {ex_und}"]
    open(os.path.join(HERE, "validate.out"), "w", encoding="utf-8").write("\n".join(rep) + "\n")
    print("\n".join(rep))


def main_exec():
    run_tasks([tuple(ln.rstrip("\n").split("\t")) for ln in open(os.path.join(HERE, "tasks.tsv"), encoding="utf-8")])


if __name__ == "__main__":
    low_priority()
    {"validate": main_validate, "run": main_run, "exec": main_exec}[sys.argv[1]]()
