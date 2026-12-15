"""Stream Gordon's ds.json (main folder stage-0 clone e936aab, 98 MB) line by line: (v, k, lam, ms, status)."""
import os
import re

# E20 copy: the path is overridable (env GORDON_DS_JSON); the default is the clone the scan used (README, Data).
DS_JSON = os.environ.get("GORDON_DS_JSON", r"F:\WIN_DATA\Documents\Coding\solverz\problems\signed-difference-sets\scratch\crosstables\data\difference-sets\ds.json")
KEY = re.compile(r'^"DS\((\d+),(\d+),(\d+),\[([\d, ]+)\]\)"\s*:\s*\{')
ST = re.compile(r'^\s*"status"\s*:\s*"([^"]*)"')


def stream():
    cur = None
    with open(DS_JSON, encoding="utf-8") as f:
        for line in f:
            m = KEY.match(line)
            if m:
                cur = (int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].replace(" ", "").split(",")])
                continue
            if cur is not None:
                m = ST.match(line)
                if m:
                    yield (*cur, m[1])
                    cur = None
