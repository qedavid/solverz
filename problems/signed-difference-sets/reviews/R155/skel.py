import re,sys
sys.stdout.reconfigure(encoding='utf-8')
B=chr(92)
P='../../../papers/P2/'
aux=open(P+'build/main.aux',encoding='utf-8',errors='replace').read()
lab={}
for m in re.finditer(r'\x5cnewlabel\{([^}]*)\}\{\{([^}]*)\}\{([^}]*)\}',aux): lab[m.group(1)]=(m.group(2),m.group(3))
files=sys.argv[1:]
envs='theorem|theoremd|lemma|lemmad|proposition|propositiond|corollary|corollaryd|result|resultd|definition|example|remark|problem'
for f in files:
    L=open(P+'sections/'+f+'.tex',encoding='utf-8').read().split('\n')
    inproof=0;start=0
    for i,l in enumerate(L,1):
        if B+'begin{proof}' in l: inproof=1;start=i
        if inproof and B+'end{proof}' in l: inproof=0; print(f'    proof {start}-{i} ({i-start+1})'); continue
        if inproof: continue
        m=re.search(r'\x5c(section|subsection|subsubsection|paragraph)\*?\{(.*?)\}',l)
        mm=re.search(r'\x5cbegin\{('+envs+r')\}(\[[^\]]*\])?',l)
        if m or mm:
            lb=re.search(r'\x5clabel\{([^}]*)\}',l+(L[i] if i<len(L) else ''))
            info=lab.get(lb.group(1),('?','?')) if lb else ('','')
            txt=(m.group(0) if m else mm.group(0))[:110]
            print(f'{f}:{i} [{info[0]} p{info[1]}] {txt}')
