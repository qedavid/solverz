"""Independent second engine on the H88 rows: round 1's ind12.exe (own lists, own join by columns; shares no code with the
structure round), each call under a job object (memory cap, below-normal priority). Order: a stratified sample first
(seed 20261119; by rule and |U|, large |U| weighted), then the rest. Resumable; appends to ind_out.tsv.
Usage: python ind_run.py <workers> <mem_mb> <sec> <listsec> <total_hours>"""
import sys, re, os, time, random, threading, concurrent.futures as cf
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rows import out as ROWS
import memrun
HERE = os.path.dirname(os.path.abspath(__file__)); IND = os.path.join(HERE, 'ind12.exe'); OUT = os.path.join(HERE, 'ind_out.tsv')
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
def order():
    rng = random.Random(20261119); first, rest = [], []
    by = {}
    for o in ROWS: by.setdefault((o['rule'], o['nU'] >= 32), []).append(o)
    quota = {('S1', False): 12, ('S1', True): 10, ('S2', False): 5, ('S2', True): 7, ('S3', False): 8, ('S3', True): 18}
    for key, lst in sorted(by.items()):
        lst = sorted(lst, key=lambda o: o['id']); rng.shuffle(lst)
        q = quota.get(key, 0); first += lst[:q]; rest += lst[q:]
    rng.shuffle(first); rest.sort(key=lambda o: o['nU'])
    return [(o, 'sample') for o in first] + [(o, 'rest') for o in rest]
if __name__ == '__main__':
    workers, mem, sec, lsec, hours = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5])
    stop = time.time() + hours * 3600
    done = {l.split('\t')[0] for l in open(OUT, encoding='utf-8')} if os.path.exists(OUT) else set()
    lock = threading.Lock()
    def one(o, tag):
        if time.time() > stop: return
        v, k, lam, inv = KEY.fullmatch(o['key']).groups()
        rc, so, note = memrun.run([IND, k, lam, inv, '--sec', str(sec), '--listsec', str(lsec)], mem, sec * 1.3 + 60)
        res = [l for l in so.splitlines() if l.startswith('RESULT')]
        r = res[0].split('\t')[1:] if res else ['error', 'no result line', '', '']
        with lock:
            with open(OUT, 'a', encoding='utf-8') as f:
                f.write('\t'.join([o['id'], o['key'], o['rule'], str(o['nU']), tag] + r[:4] + [note]) + '\n')
    todo = [(o, t) for o, t in order() if o['id'] not in done]
    with cf.ThreadPoolExecutor(workers) as ex: list(ex.map(lambda a: one(*a), todo))
    print('finished', len(todo))
