#!/bin/bash
# DFS-only rows: one process at a time, below-normal priority. Output dfs_rows.out.
cd "problems/signed-difference-sets/scratch/parallel/round2/H90"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
nice -n 10 python -u try_quots.py N44369 0 0 600 2,2,10 2,10,10 10,10 >> dfs_rows.out 2>&1
nice -n 10 python -u try_quots.py N44719 0 0 600 2,2,10 2,10,10 10,10 >> dfs_rows.out 2>&1
nice -n 10 python -u qimg.py --row N44979 --quot 2,2,10,10 --time 1800 >> dfs_rows.out 2>&1
nice -n 10 python -u qimg.py --row N14422 --quot 3,3,3,3 --time 1200 >> dfs_rows.out 2>&1
nice -n 10 python -u qimg.py --row N1228 --quot 3,3,9 --time 1800 >> dfs_rows.out 2>&1
echo CHAIN-DONE >> dfs_rows.out
