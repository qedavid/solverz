import sys
sys.stdout.reconfigure(encoding='utf-8')
t=open('main.txt',encoding='utf-8',errors='replace').read().split('\f')
import re
for q in sys.argv[1:]:
    hits=[i+1 for i,s in enumerate(t) if q.lower() in re.sub(r'\s+',' ',s).lower()]
    print(q,'->',hits)
