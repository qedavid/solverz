# R152: DGS71 Section 2 remark (ii) on the three Table 6 cases with k = v-1: m = n must be a square delta^2 and
# delta | 16 lam_sys^2 - 1, lam_sys from k_sys = (v-1-b)/2, k_sys - lam_sys = (m-1)/4, b = +-s.
from math import isqrt
for v,k,lam in [(243,242,49),(244,243,74)]:
    n=k-lam; s2=k+lam*(v-1); s=isqrt(s2); assert s*s==s2
    print((v,k,lam),'n',n,'n mod 4',n%4,'square',isqrt(n)**2==n,'s',s)
    if isqrt(n)**2==n:
        d=isqrt(n)
        for b in (s,-s):
            ks=(v-1-b)//2; ls=ks-(n-1)//4
            print('  b',b,'k_sys',ks,'lam_sys',ls,'16 lam^2-1',16*ls*ls-1,'divisible by delta',(16*ls*ls-1)%d==0,'delta | s',s%d==0)
