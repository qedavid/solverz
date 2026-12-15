import csv, collections, sys
P='F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/'
J=P+'scratch/johnson/raw/data/sds-2026-11-v1.1/'
def ours():
    return {r['key']:r for r in csv.DictReader(open(P+'instances.csv',encoding='utf-8'))}
def theirs():
    return {r['key']:r for r in csv.DictReader(open(J+'classification.csv',encoding='utf-8'))}
