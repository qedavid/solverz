#!/bin/bash
# queue4.sh (thread B): full list comparisons at ranks 5-16 for 40 minutes, then the A1 lattices, then my variants
cd "problems/signed-difference-sets/scratch/parallel/4-ant"
MAXD=200 timeout 2400 python -u cmp_batch.py 0 1 300 200 5 16 > logs/cmp_0.log 2>&1
taskkill //F //IM latmin3.exe > /dev/null 2>&1
python -u hook_a1.py 0 1 12 > logs/hook_a1.log 2>&1
python -u variants.py 0 1 20 30 > logs/variants.log 2>&1
python -u t_ideal.py 39:2 35:2 33:2 45:2 28:3 36:5 51:2 > logs/t_ideal_unram.log 2>&1
