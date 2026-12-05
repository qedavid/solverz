# their_list.py M n [sec]: the target engine's list (a copy of its code in their_eng/, run unchanged) -> lists/their_M_n.txt
import sys, os, time, json, hashlib
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'their_eng'))
import join as J, spec4 as spec
def their(M, n, sec=120):
    st = {}; t0 = time.time()
    try:
        S = spec.full_solutions(M, n, time.time() + sec, st)
        L = sorted(tuple(int(x) for x in a) for a in S); status = 'ok'
    except J.Cut as e:
        L, status = None, 'cut: ' + str(e)
    spec._FULL.clear()
    return L, status, st, round(time.time() - t0, 2)
if __name__ == '__main__':
    M, n = int(sys.argv[1]), int(sys.argv[2]); sec = float(sys.argv[3]) if len(sys.argv) > 3 else 120
    L, status, st, wall = their(M, n, sec)
    print(M, n, status, None if L is None else len(L), wall, json.dumps(st.get('full')), {k: v for k, v in st.items() if k != 'full'})
