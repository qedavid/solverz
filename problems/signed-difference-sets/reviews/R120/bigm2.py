import os, sys, random
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'boot.py')).read())
from dp import only_monomial
random.seed(7); bad = 0; tried = 0
for trial in range(400):
    m = random.randint(5, 22)
    thr = (m * m - m) // 2
    sizes = [1] + [random.randint(thr + 1, thr + 40) for _ in range(random.randint(1, 5))]
    tried += 1
    if not only_monomial(sizes, m): bad += 1; print('counterexample', m, sizes)
# boundary: one orbit of size exactly (m^2-m)/2 should be allowed to break it
print('tried', tried, 'bad', bad, 'boundary m=5 sizes [1,10]:', only_monomial([1, 10], 5), '[1,9]:', only_monomial([1, 9], 5))
