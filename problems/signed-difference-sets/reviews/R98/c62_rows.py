import sys, re; sys.path.insert(0, '.')
from common import *
def c62_rows():
    R = rows(); out = []
    for i in ids('C62'):
        r = R[i]; v, k, l, ms = parse(r['key']); mod = r['lean'].split('.')[2]
        src = open(f'{ROOT}/lean/SignedDifferenceSets/OrbitLatticeRows/{mod}.lean', encoding='utf-8').read()
        blk = re.search(r'\nnamespace %s\n(.*?)\nend %s\n' % (i, i), src, re.S).group(1)
        b = re.sub(r'\s+', ' ', blk)
        m = re.search(r'RowOK (\d+) (\d+) \(?(-?\d+) : ℤ\)? (\d+) (\d+)', b)
        th = re.search(r'theorem (\w+) : ¬ HasSDS \(ZMod (\d+)\) (\d+) \(?(-?\d+)\)?', b) or re.search(r'theorem (\w+) : ¬ HasSDS \(ZMod (\d+)\) (\d+) \(?(-?\d+)', src[src.find(r['lean'].split('.')[-1]):][:300])
        vv, kk, ll, t, q = map(int, m.groups())
        out.append(dict(id=i, v=v, k=k, l=l, t=t, q=q, ok=(vv, kk, ll) == (v, k, l) and ms == [v]))
    return out
if __name__ == '__main__':
    for d in c62_rows(): print(d)
