#!/bin/bash
# queue6.sh (thread A, from 16:58): pruning mode of xrow against brute force, then a sample of lists with phi(M) > 200
cd "problems/signed-difference-sets/scratch/parallel/4-ant"
python -u t_row.py 12 2,6 3,3 2,8 4,4 2,2,4 > logs/t_row_prune.log 2>&1
MIND=200 timeout 540 python -u cmp_batch.py 0 1 200 200 0 4 > logs/cmp_big.log 2>&1
