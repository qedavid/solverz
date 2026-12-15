import sys,re
sys.stdout.reconfigure(encoding='utf-8')
t=open('main.txt',encoding='utf-8',errors='replace').read().split('\f')
a,b=int(sys.argv[1]),int(sys.argv[2])
for p in range(a,b+1):
    s=re.sub(r'[ \t]{3,}','  ',t[p-1])
    s=re.sub(r'\n\s*\n+','\n',s)
    print(f'=== PDF p.{p}'); print(s)
