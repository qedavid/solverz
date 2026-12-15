"""Every ref in papers/P2 sections and figures: missing labels, and the word before the ref vs the label's kind."""
import re, os, glob, labels
BS = chr(92)
P2 = labels.P2
L = labels.load()
files = sorted(glob.glob(os.path.join(P2,'sections','*.tex'))+glob.glob(os.path.join(P2,'figures','*.tex'))+[os.path.join(P2,'build',x+'.tex') for x in ['families','reach','census','existence','existence-credits','existence-methods','existence-nonmult','existence-triples','numbers_open','method','crosstables','tab-smallest-open','figures','sieve']])
pat = re.compile(r'([A-Za-z.]+)?(~|\s)?' + re.escape(BS) + r'(?:ref|eqref|autoref)\{([^}]*)\}')
kindword = {'theorem':['Theorem','Theorems','Thm.','Thms.'],'lemma':['Lemma','Lemmas'],'proposition':['Proposition','Propositions','Prop.','Props.'],'corollary':['Corollary','Corollaries','Cor.','Cors.'],
 'result':['Result','Results'],'example':['Example','Examples','Ex.'],'remark':['Remark','Remarks','Rem.'],'definition':['Definition','Definitions'],
 'table':['Table','Tables'],'figure':['Figure','Figures'],'section':['Section','Sections','Appendix','Appendices','S'],'subsection':['Section','Sections','Appendix','S','App.'],
 'appendix':['Appendix','Appendices','App.'],'equation':[],'enumi':['Problem','Problems'],'subsubsection':['Section']}
for f in files:
    for i,line in enumerate(open(f,encoding='utf-8'),1):
        if line.lstrip().startswith('%'): continue
        for m in pat.finditer(line):
            key = m.group(3); word = m.group(1) or ''
            if key not in L: print('MISSING', os.path.basename(f), i, key); continue
            anchor = L[key][2]
            am = re.search(r'\{([a-z*]+)\.[^}]*\}\{\}\}$', anchor)
            kind = am.group(1).rstrip('*') if am else '?'
            if word and word[0].isupper() and kind in kindword and kindword[kind] and word not in kindword[kind]:
                print('KIND', os.path.basename(f), i, word, key, L[key][0], kind)
