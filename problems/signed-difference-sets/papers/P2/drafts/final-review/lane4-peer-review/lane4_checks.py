"""Lane 4: spot checks of numbers behind the highlighted results and a few examples."""
from math import gcd
def selfconj(p, e):
    ep = e
    while ep % p == 0: ep //= p
    if ep == 1: return True
    x = 1
    for f in range(1, 2*ep+2):
        x = x*p % ep
        if x == ep-1: return True
    return False
# Theorem 4.12
print('2 sc mod 65', selfconj(2,65), '5 sc mod 13', selfconj(5,13), '2 sc mod 195', selfconj(2,195), '5 sc mod 195', selfconj(5,195))
# p-group: p self-conjugate modulo p^J by the definition of Section 2.1
print('3 sc mod 27', selfconj(3,27), '2 sc mod 16', selfconj(2,16))
# Example 4.23
print('s^2 for (112,84,20):', 84+20*111, 48**2)
# Example 6.5: t = 1+10j in M(121,100)?
print(all(any(pow(11,f,100)==(1+10*j)%100 for f in range(100)) and gcd(1+10*j,100)==1 for j in range(10)), 40*121, 100*10*4)
# Example 7.17: free elements at p0=95
v=475; T=sorted({pow(11,f,v) for f in range(1,400)})
free=[x for x in range(v) if all((t*x - x - 95) % v for t in T)]
print('T size', len(T), 'free', len(free), all(x%5==0 for x in free), 238+117*474, 236**2)
# Example 5.11
print(pow(13,5,69), pow(3,3,23), 64+25*68, 42**2)
