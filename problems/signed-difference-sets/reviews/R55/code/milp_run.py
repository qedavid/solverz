"""Run specmilp over rows. Usage: python milp_run.py <out.tsv> <cap> <workers> <ids file or comma list>. Resumable."""
import sys, os, json, multiprocessing as mp
import lowprio
import rows
def work(args):
    rid, cap = args
    import lowprio, specmilp
    I = rows.instances()[rid]
    try:
        verdict, info = specmilp.build_and_solve(list(I["shape"]), I["k"], I["lam"], cap=cap, galois=os.environ.get("O4_GALOIS") == "1")
    except Exception as ex:
        verdict, info = 'error', {'err': repr(ex)[:200]}
    st = info.pop('set', '')
    return '\t'.join([rid, I['key'], verdict, json.dumps(info), st])
if __name__ == '__main__':
    out, cap, nw, src = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    ids = open(src).read().split() if os.path.exists(src) else src.split(',')
    done = set()
    if os.path.exists(out): done = {l.split('\t')[0] for l in open(out) if l.strip()}
    todo = [(r, cap) for r in ids if r not in done]
    with mp.Pool(nw, maxtasksperchild=1) as pool:
        for line in pool.imap_unordered(work, todo):
            with open(out, 'a') as f: f.write(line + '\n')
            print(line[:200], flush=True)
