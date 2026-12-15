import sys,os,re; D=sys.argv[1]; sys.path.insert(0,D); from load import *
sys.stdout.reconfigure(encoding='utf-8')
O=ours(); T=theirs(); C=collections.Counter
appr={}
for line in open(P+'solutions.md',encoding='utf-8'):
    m=re.match(r'^\| (Z\d+) \|',line)
    if m:
        cells=[c.strip() for c in line.replace(chr(92)+'|','~').split('|')[1:-1]]
        appr[m.group(1)]=cells[6] if len(cells)>6 else '?'
def dates(r): return re.findall(r'(2026-\d\d-\d\d)',r['record'])
def ver(r):
    ds=dates(r)
    if not ds: return 'undated'
    if min(ds)<='2026-11-24': return 'v1.0?'
    if min(ds)>='2026-11-26': return 'v1.1'
    return '11-25'
rows=collections.defaultdict(list)
for k,o in O.items():
    for z in re.findall(r'Z\d+',o['solution']): rows[z].append(k)
out=csv.writer(open(os.path.join(D,'priority-by-solution.tsv'),'w',newline='',encoding='utf-8'),delimiter='\t')
hdr=['Z','approved','our_rows','in_v2.0_open','they_settle_same','they_open','conflict','min_their_record_date','v1.0?(record<=11-24)','11-25','v1.1(record>=11-26)','undated','novelty_has_solverz','novelty_other_sources','also_claimed_has_solverz','tiers']
out.writerow(hdr)
det=csv.writer(open(os.path.join(D,'priority-by-row.tsv'),'w',newline='',encoding='utf-8'),delimiter='\t')
det.writerow(['Z','id','key','our_status','their_verdict','tier','record_dates','version_proxy','also_claimed_by','novelty','first_recorded_here'])
tot=C()
for z in sorted(rows,key=lambda z:int(z[1:])):
    ks=rows[z]; inT=[k for k in ks if k in T]
    M={'no set':'none','set':'exists','open':'open'}
    same=[k for k in inT if M[T[k]['verdict']]==O[k]['status']]
    op=[k for k in inT if T[k]['verdict']=='open']
    conf=[k for k in inT if T[k]['verdict']!='open' and M[T[k]['verdict']]!=O[k]['status']]
    vc=C(ver(T[k]) for k in same)
    md=min([min(dates(T[k])) for k in same if dates(T[k])] or ['-'])
    nov=C(); hs=0; acs=0
    for k in same:
        n=T[k]['novelty']; srcs=[s.strip() for s in n.replace('found in','').split(',')] if n.startswith('found in') else []
        if 'solverz' in srcs: hs+=1
        for s in srcs:
            if s!='solverz': nov[s]+=1
        if 'solverz' in T[k]['also_claimed_by']: acs+=1
    tiers=C(T[k]['tier'] for k in same)
    out.writerow([z,appr.get(z,'?'),len(ks),len(inT),len(same),len(op),len(conf),md,vc['v1.0?'],vc['11-25'],vc['v1.1'],vc['undated'],hs,'; '.join(f'{a} {b}' for a,b in nov.most_common()),acs,'; '.join(f'{a} {b}' for a,b in tiers.most_common())])
    for k in ks:
        t=T.get(k)
        det.writerow([z,O[k]['id'],k,O[k]['status'],t['verdict'] if t else '(not v2.0 Open)',t['tier'] if t else '', ' '.join(sorted(set(dates(t)))) if t else '', ver(t) if t and t['verdict']!='open' else '', t['also_claimed_by'] if t else '', t['novelty'] if t else '', t['first_recorded_here'] if t else ''])
    tot.update({'rows':len(ks),'inT':len(inT),'same':len(same),'open':len(op),'conf':len(conf),'v10':vc['v1.0?'],'v11':vc['v1.1'],'1125':vc['11-25'],'und':vc['undated'],'solverz_nov':hs})
print(tot)
