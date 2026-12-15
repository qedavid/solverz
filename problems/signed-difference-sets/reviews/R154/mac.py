"""Load every macro of papers/P2/build/*.tex; print some or grep. Usage: mac.py NAME... | mac.py -g REGEX"""
import re, sys, os
BS = chr(92)
P2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'papers', 'P2')
NC = re.escape(BS+'newcommand{'+BS) + r'([A-Za-z]+)' + re.escape('}') + r'(?:\[\d\])?' + re.escape('{')
DF = re.escape(BS+'expandafter'+BS+'def'+BS+'csname ') + r'([A-Za-z0-9]+)' + re.escape(BS+'endcsname{') + r'([^}]*)' + re.escape('}')
def load():
    m = {}
    for f in ['numbers','existence','figures','sieve','census','numbers_open','crosstables','method']:
        t = open(os.path.join(P2,'build',f+'.tex'),encoding='utf-8').read()
        for mm in re.finditer(NC, t):
            i = mm.end(); d = 1; j = i
            while d:
                if t[j]=='{': d+=1
                elif t[j]=='}': d-=1
                j+=1
            m[mm.group(1)] = (t[i:j-1], f)
        for mm in re.finditer(DF, t):
            m[mm.group(1)] = (mm.group(2), f)
    return m
if __name__ == '__main__':
    m = load()
    if sys.argv[1] == '-g':
        r = re.compile(sys.argv[2])
        for k,(v,f) in m.items():
            if r.search(k) or r.search(v): print(k, '=', v[:200], '['+f+']')
    else:
        for k in sys.argv[1:]: print(k, '=', m.get(k, ('MISSING',''))[0][:300], '['+m.get(k,('',''))[1]+']')
