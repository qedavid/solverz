"""E30: R101's (64, 21, 8, 6) PDS search re-run with its controls, below-normal priority, WORKERS jobs at a time.
python run_all.py -> one .out file per job in out/ (stdout of the job)."""
import ctypes
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
WORKERS = int(sys.argv[1]) if len(sys.argv) > 1 else 4
PY = sys.executable
JOBS = [  # (output name, script, args)
    # controls: known counts
    ("dfs_8_8", "pds_dfs.py", ["8,8"]),            # 256 (Malandro-Smith 2018, Table 2)
    ("dfs_64", "pds_dfs.py", ["64"]),              # 0 (no PDS in cyclic groups)
    ("bf_8_8", "bf.py", ["8,8", "21", "8", "6"]),  # independent: 256
    ("bf_64", "bf.py", ["64", "21", "8", "6"]),
    ("sub8", "subgroups8.py", []),                 # 275 order-8 subgroups, 7680 trivially meeting pairs
    ("split_7_6_0", "pds_e4c4_split.py", ["7", "7", "-1"]),    # (64,7,6,0): 275
    ("split_14_6_2", "pds_e4c4_split.py", ["14", "6", "-2"]),  # (64,14,6,2): 7680
    # the six groups
    ("dfs_4_16", "pds_dfs.py", ["4,16"]),
    ("dfs_2_2_16", "pds_dfs.py", ["2,2,16"]),
    ("dfs_2_4_8", "pds_dfs.py", ["2,4,8"]),
    ("dfs_2_2_2_8", "pds_dfs.py", ["2,2,2,8"]),
    ("split_21_5_-3", "pds_e4c4_split.py", ["21", "5", "-3"]),  # C2^4 x C4
    ("bf_4_16", "bf.py", ["4,16", "21", "8", "6"]),
    ("bf_2_2_16", "bf.py", ["2,2,16", "21", "8", "6"]),
    ("bf_2_4_8", "bf.py", ["2,4,8", "21", "8", "6"]),
    ("dfs_4_4_4", "pds_dfs.py", ["4,4,4"]),  # 56 million nodes (R101): last
]


def low():
    try:
        k = ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(), 0x4000)
    except Exception:  # noqa: BLE001
        pass


def job(j):
    name, script, args = j
    out = os.path.join(HERE, "out", name + ".out")
    if os.path.exists(out) and os.path.getsize(out):
        return
    with open(out, "w", encoding="utf-8") as f:
        subprocess.run([PY, os.path.join(HERE, script)] + args, cwd=HERE, stdout=f, stderr=subprocess.STDOUT)


if __name__ == "__main__":
    low()  # children inherit the priority class
    os.makedirs(os.path.join(HERE, "out"), exist_ok=True)
    with ThreadPoolExecutor(WORKERS) as ex:
        list(ex.map(job, JOBS))
