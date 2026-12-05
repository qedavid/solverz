"""Load Gordon's cwm.json (trailing comma tolerated). Keys are CW(n, s), weight k = s^2."""
import json, re
def load(path):
    t = open(path, encoding='utf-8').read()
    t = re.sub(r',\s*}\s*$', '}', t)
    d = json.loads(t)
    out = {}
    for key, v in d.items():
        n, s = map(int, re.fullmatch(r'CW\((\d+),(\d+)\)', key).groups())
        out[(n, s)] = v
    return out
