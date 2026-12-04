import sys, re; sys.path.insert(0, '.')
from common import *
def c80_rows():
    R = rows(); out = []
    src = ''.join(open(f'{ROOT}/lean/SignedDifferenceSets/TwoAdicJoinRows/Part0{i}.lean', encoding='utf-8').read() for i in range(1, 5))
    for i in ids('C80'):
        v, k, l, ms = parse(R[i]['key'])
        blk = re.search(r'\nnamespace %s\n(.*?)\nend %s\n' % (i, i), src, re.S).group(1)
        b = re.sub(r'\s+', ' ', blk)
        m = re.search(r'theorem not_hasSDS : ¬ HasSDS \((.*?)\) (\d+) \(?(-?\d+)\)? := not_hasSDS_of_row \(ms := \[([\d, ]*)\]\) \(us := \[([\d, ]*)\]\) \(r := (\d+)\) \(q := (\d+)\) \(e := (\d+)\) \(s0 := (\d+)\)', b)
        G, kk, ll, mss, us, r, q, e, s0 = m.groups()
        shp = re.search(r'shape `(\w+)`', b).group(1)
        L = lambda s: [int(x) for x in s.split(',')]
        out.append(dict(id=i, v=v, k=k, l=l, ms=ms, G=G, kk=int(kk), ll=int(ll), mss=L(mss), us=L(us), r=int(r), q=int(q), e=int(e), s0=int(s0), shape=shp))
    return out
if __name__ == '__main__':
    bad = 0
    for d in c80_rows():
        okG = d['G'] == ' × '.join(f'ZMod {x}' for x in d['ms']) and d['kk'] == d['k'] and d['ll'] == d['l'] and d['mss'] == d['ms']
        bad += not okG
        print(d['id'], d['ms'], (d['v'], d['k'], d['l']), 'stmt ok' if okG else 'STMT MISMATCH', 'U', d['us'], 'r', d['r'], 'q', d['q'], 'e', d['e'], 's0', d['s0'], d['shape'])
    print('mismatches', bad)
