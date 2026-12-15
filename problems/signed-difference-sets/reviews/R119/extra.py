import sys,os,re; D=sys.argv[1]; sys.path.insert(0,D); from load import *
C=collections.Counter
X=list(csv.DictReader(open(os.path.join(D,'they_settle_we_open.tsv'),encoding='utf-8'),delimiter='\t'))
EC={r['key']:r for r in csv.DictReader(open(J+'exclusion-checks.csv',encoding='utf-8'))}
CERT=json.load(open(J+'certificates.json'))['certificates'] if False else None
import json; CERT=json.load(open(J+'certificates.json'))['certificates']
LT=collections.defaultdict(list)
for r in csv.DictReader(open(J.replace('data/sds-2026-11-v1.1/','lean/sds-2026-11-lean/')+'rows-to-theorems.tsv',encoding='utf-8'),delimiter='\t'): LT[r['row_key']].append(r['declaration'])
ex=[r for r in X if r['their_verdict']=='no set']
print('exclusions only they settle',len(ex))
print('python replay status', C(EC[r['key']]['status'] for r in ex))
print('tier x replay', C((r['tier'],EC[r['key']]['status']) for r in ex).most_common(20))
crit=C(c for r in ex for c in EC[r['key']]['criteria'].split(';') if c)
print('criteria firing (row counts):',crit.most_common(60))
print('certificate criteria', C(CERT[r['key']]['criterion'] for r in ex if r['key'] in CERT))
fam=lambda f: re.sub(r'-?2026-\d\d-\d\d.*','',f)
print('record families', C(fam(f) for r in ex for f in r['record'].split(';')).most_common(45))
lean=[r for r in ex if r['tier']=='lean']; print('lean rows',len(lean), C(LT[r['key']][0].rsplit('.',1)[0] for r in lean).most_common(20))
st=[r for r in X if r['their_verdict']=='set']; print('sets record families',C(fam(f) for r in st for f in r['record'].split(';')).most_common(20))
w=csv.writer(open(os.path.join(D,'they_settle_we_open_methods.tsv'),'w',newline='',encoding='utf-8'),delimiter='\t')
w.writerow(['key','id','their_verdict','tier','python_replay_status','criteria_firing','certificate','lean_declarations','record','critic','novelty'])
for r in X:
    e=EC.get(r['key'],{'status':'(set)','criteria':''})
    w.writerow([r['key'],r['id'],r['their_verdict'],r['tier'],e['status'],e['criteria'],json.dumps(CERT.get(r['key'],'')),';'.join(LT.get(r['key'],[])),r['record'],r['critic'],r['novelty']])
