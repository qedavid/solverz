#!/bin/bash
# queue5.sh (thread C): second pass over the rows cut in the first pass, then the first pass continues (with pruning)
cd "problems/signed-difference-sets/scratch/parallel/4-ant"
python -u row_pass2.py 150 > logs/row_pass2.log 2>&1
A1STEP=4 python -u row_batch.py 0 1 90 > logs/row_0.log 2>&1
