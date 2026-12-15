"""Names given to labelled statements in generated tables (reach, families, existence-*) vs the statement's own title."""
import re, os, glob, labels
BS = chr(92)
P2 = labels.P2
L = labels.load()
title = {}
for k,(num,page,rest) in L.items():
    m = re.match(r'\{(.*)\}\{[a-z*]+\.[^}]*\}\{\}\}$', rest)
    title[k] = m.group(1) if m else rest
for f in ['reach','families','existence-methods','existence-credits','existence-triples']:
    t = open(os.path.join(P2,'build',f+'.tex'),encoding='utf-8').read()
    for m in re.finditer(r'raggedright ([^&]{3,80}?),? (?:Thm|Prop|Cor|Ex|Lemma|Result)s?\.?~' + re.escape(BS) + r'ref\{([^}]*)\}', t):
        nm, k = m.group(1).strip(), m.group(2)
        print(f, '|', nm, '|', k, L.get(k,('?',))[0], '|', title.get(k,'?')[:70])
