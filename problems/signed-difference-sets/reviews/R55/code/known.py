"""Known sets from objects/ and every round's sets.tsv, verified here by integer autocorrelation (O4's own code)."""
import os, re, glob, csv, json, numpy as np
import rows

def autocorr(arr):
    F = np.fft.fftn(arr.astype(float))
    a = np.fft.ifftn(F * np.conj(F)).real
    r = np.rint(a)
    assert np.abs(a - r).max() < 1e-6
    return r.astype(np.int64)

def is_sds(arr, k, lam):
    if int(np.count_nonzero(arr)) != k: return False
    a = autocorr(arr)
    flat = a.reshape(-1)
    return flat[0] == k and np.all(flat[1:] == lam)

def from_string(shape, s):
    m = {'+': 1, '-': -1, '0': 0}
    return np.array([m[c] for c in s], dtype=np.int64).reshape(shape)

def load_objects():
    out = []
    for p in glob.glob(rows.WT + "/objects/O*.txt"):
        lines = open(p, encoding='utf-8').read().split('\n')
        hdr = lines[0].split()
        grp = hdr[0]; vkl = tuple(int(x) for x in hdr[1].strip('()').split(','))
        shape = tuple(int(x) for x in grp.replace('C', '').split('x'))
        arr = np.zeros(shape, dtype=np.int64)
        for ln in lines[1:]:
            ln = ln.strip()
            if not ln: continue
            *c, sg = ln.split()
            arr[tuple(int(x) for x in c)] = 1 if sg == '+' else -1
        out.append((os.path.basename(p)[:-4], shape, vkl, arr))
    return out

SET_FILES = ["2026-11-15-structure/sets.tsv", "2026-11-15-constructions/sets.tsv", "2026-11-15-ant/sets.tsv",
             "2026-11-15-transfer-a/sets.tsv", "2026-11-15-search/sets.tsv", "2026-11-15-search/sets2.tsv"]

def load_sets():
    out = []
    for f in SET_FILES:
        p = rows.ID8 + "/" + f
        if not os.path.exists(p): continue
        for r in csv.reader(open(p, encoding='utf-8'), delimiter='\t'):
            if not r or not r[0].startswith('N'): continue
            if not r[1].startswith('SDS'):
                v, k, lam = int(r[1]), int(r[2]), int(r[3]); shape = tuple(json.loads(r[4]))
                arr = np.zeros(v, dtype=np.int64)
                for x in r[5].split(): arr[int(x)] = 1
                for x in r[6].split(): arr[int(x)] = -1
                if len(shape) == 1:
                    out.append((r[0] + '@' + f.split('/')[0][11:], shape, (v, k, lam), arr.reshape(shape)))
                continue
            v, k, lam, shape = rows.parse_key(r[1])
            s = r[2].strip()
            if len(s) != v or set(s) - set('+-0'): continue
            out.append((r[0] + '@' + f.split('/')[0][11:], shape, (v, k, lam), from_string(shape, s)))
    p = rows.ID8 + "/2026-11-15-transfer-c/sets.tsv"
    for r in csv.reader(open(p, encoding='utf-8'), delimiter='\t'):
        if not r or not r[0].startswith('N'): continue
        v, k, lam, shape = rows.parse_key(r[1])
        out.append((r[0] + '@transfer-c', shape, (v, k, lam), np.array(json.loads(r[2]), dtype=np.int64).reshape(shape)))
    p = rows.SC + "/library/coverage/join/sets.tsv"
    if os.path.exists(p):
        for r in csv.reader(open(p, encoding='utf-8'), delimiter='\t'):
            if not r or not r[0].startswith('N'): continue
            try:
                v, k, lam, shape = rows.parse_key(r[1])
            except Exception: continue
            s = r[2].strip()
            if len(s) == v and not set(s) - set('+-0'):
                out.append((r[0] + '@join', shape, (v, k, lam), from_string(shape, s)))
    return out

def all_known(verbose=False):
    good = []; bad = []
    for name, shape, (v, k, lam), arr in load_objects() + load_sets():
        (good if is_sds(arr, k, lam) else bad).append((name, shape, (v, k, lam), arr))
    if verbose: print("verified", len(good), "failed", len(bad), [b[0] for b in bad][:20])
    return good

if __name__ == '__main__':
    all_known(True)
