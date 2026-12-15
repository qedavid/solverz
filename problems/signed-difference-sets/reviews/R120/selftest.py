import os, sys
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'boot.py')).read())
import random, sys
sys.path.insert(0,'.')
import thm
from dp import only_monomial
random.seed(1); bad=0
for trial in range(3000):
    m=random.randint(2,7)
    sizes=[1]+[random.choice([1,2,3,4,5,6,8,10,12]) for _ in range(random.randint(0,6))]
    a=thm.monomial_only_brute(sizes,m); b=only_monomial(sizes,m)
    if a!=b: bad+=1; print(sizes,m,a,b)
print('disagreements',bad)
