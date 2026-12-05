#!/bin/bash
cd "problems/signed-difference-sets/scratch/parallel/round2/H90"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
nice -n 10 python -u qimg.py --row N44979 --quot 2,2,10,10 --time 3600 --iv 4 >> dfs_rows.out 2>&1
nice -n 10 python -u qimg.py --row N1228 --quot 3,3,9 --time 3600 --iv 4 >> dfs_rows.out 2>&1
echo CHAIN2-DONE >> dfs_rows.out
