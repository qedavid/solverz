import json,sys
from mycheck import check,parse
from theoremA import test
d=json.load(open(sys.argv[1])); rows=0; tot=0; nb=0; checked=0; skipped=0
for key,v in d.items():
    if 'sets' not in v: continue
    vv,k,l,ms=parse(key)
    for st in v['sets']:
        P,N=st[0],st[1]
        norm=lambda L:[list(x) if isinstance(x,list) else [x] for x in L]
        P,N=norm(P),norm(N)
        if check(key,P,N)!='ok': skipped+=1; continue
        checked+=1
        f,b=test(key,P,N); tot+=f; rows+=bool(f)
        if b: nb+=1; print('VIOLATION',key,b[:5])
print('Gordon sets passing my checker',checked,'skipped (coords not in key group)',skipped,'fires on',rows,'firings',tot,'violations',nb)
