import re, json, sys, ast
sys.stdout.reconfigure(encoding="utf-8")
U = r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/unpacked'
sets = json.load(open('sets.json'))
def cmp(setf, D, ms):
    sms, sk, slam, sD = sets[setf]
    sD = {tuple(c): s for c, s in sD}
    print(setf, 'factors equal' if sms == ms else ('FACTORS', sms, ms), 'EQUAL' if D == sD else 'DIFFERS', len(D))
for n, setf in [('N49', 'SDS(25,12,1,[5,5]).txt'), ('N61', 'SDS(27,10,1,[3,3,3]).txt'), ('N62', 'SDS(27,10,1,[3,9]).txt'),
                ('N67', 'SDS(27,14,5,[3,3,3]).txt'), ('N68', 'SDS(27,14,5,[3,9]).txt'), ('N73', 'SDS(27,17,8,[3,3,3]).txt')]:
    s = open(U + '/SignedDifferenceSets/Answer/%s.lean' % n, encoding='utf-8').read()
    m = re.search(r'def sds : (.*?) → SignType := fun p =>\s*\((.*?)\)\s*(p\.1[^\n]*)', s, re.S)
    ms = [int(x) for x in re.findall(r'ZMod (\d+)', m[1])]
    arr = ast.literal_eval(m[2].replace('![', '['))
    acc = m[3].strip()
    D = {}
    def walk(a, pre):
        if isinstance(a, list):
            for i, b in enumerate(a): walk(b, pre + (i,))
        elif a: D[pre] = a
    walk(arr, ())
    print(n, acc, end=' ')
    cmp(setf, D, ms)
s = open(U + '/SignedDifferenceSets/BeyondSets/O532/Set.lean', encoding='utf-8').read()
p = int(re.search(r'def plus : ℕ := (0x[0-9a-f]+)', s)[1], 16); q = int(re.search(r'def minus : ℕ := (0x[0-9a-f]+)', s)[1], 16)
D = {(i,): (1 if (p >> i) & 1 else -1) for i in range(4201) if ((p >> i) | (q >> i)) & 1}
cmp('SDS(4201,2625,65,[4201]).txt', D, [4201])
t = open(U + '/SignedDifferenceSets/BeyondSets/O532.lean', encoding='utf-8').read()
print('O532 hasSDS stmt:', re.search(r'theorem hasSDS[^\n]*\n[^\n]*', t)[0])
