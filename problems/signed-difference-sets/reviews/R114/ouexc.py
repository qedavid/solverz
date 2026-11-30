# How often does the exception clause of OU matter? All parameter sets (no Lemma Q filter), all abelian groups.
import math
from rlib import family
from table import groups_of_order, lemma_OU, lemma_Q, gname, order2
for t in range(2, 13):
    tot = dead = 0; exc = []
    for P in family(t):
        for g in groups_of_order(P["w"]):
            tot += 1
            if lemma_OU(P, g, exc) is not None: dead += 1
    print(f"t={t}: groups {tot}, killed by OU alone {dead}, exception fired (ord > M, inequality satisfied) {len(exc)}")
    for x in exc[:6]: print("     ", x)
