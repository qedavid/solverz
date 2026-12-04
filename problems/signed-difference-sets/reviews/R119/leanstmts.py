import csv,re,sys,collections,os
sys.stdout.reconfigure(encoding="utf-8")
L=sys.argv[1]
rows=list(csv.DictReader(open(os.path.join(L,'rows-to-theorems.tsv'),encoding='utf-8'),delimiter='\t'))
cache={}
def stmt(file,decl):
    if file not in cache: cache[file]=open(os.path.join(L,file),encoding='utf-8').read()
    s=cache[file]; short=decl.split('.')[-1]
    m=re.search(r'(theorem|lemma)\s+'+re.escape(short)+r'\b(.*?):=',s,re.S)
    return re.sub(r'\s+',' ',m.group(2)) if m else None
shapes=collections.Counter(); ex={}; missing=0; out=[]
for r in rows:
    st=stmt(r['file'],r['declaration'])
    if st is None: missing+=1; out.append((r['row_key'],r['declaration'],'MISSING')); continue
    sh=re.sub(r'\d+','#',st); shapes[sh]+=1; ex.setdefault(sh,(r['row_key'],st)); out.append((r['row_key'],r['declaration'],st))
print('citations',len(rows),'distinct rows',len({r['row_key'] for r in rows}),'missing decl',missing)
for sh,c in shapes.most_common(40): print(c,'|',sh[:230],'| e.g.',ex[sh][0])
w=csv.writer(open('lean-statements.tsv','w',newline='',encoding='utf-8'),delimiter='\t'); w.writerow(['row_key','declaration','statement']); w.writerows(out)
