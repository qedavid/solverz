#!/bin/bash
# queue1.sh: the small checks, one after the other (one thread)
cd "problems/signed-difference-sets/scratch/parallel/4-ant"
python -u cmp1.py 95:55 > logs/cmp1_95_55.log 2>&1
python -u t_ideal.py 39:3 39:13 36:2 36:3 45:3 45:5 25:5 27:3 32:2 35:5 35:7 33:3 33:11 52:2 52:13 60:2 60:3 60:5 56:2 56:7 63:3 63:7 65:5 65:13 77:7 77:11 84:2 84:3 84:7 91:7 91:13 105:3 105:5 105:7 117:3 117:13 95:5 95:19 > logs/t_ideal.log 2>&1
python -u a4_rows.py > logs/a4.log 2>&1
python -u t_row.py 16 2,8 4,4 2,2,4 2,2,2,2 > logs/t_row16.log 2>&1
python -u variants.py 0 1 40 90 > logs/variants.log 2>&1
python -u hook_a1.py 0 1 6 > logs/hook_a1.log 2>&1
python -u t_ideal.py 39:3 39:13 36:2 36:3 45:3 45:5 25:5 27:3 32:2 35:5 35:7 33:3 33:11 52:2 52:13 60:2 60:3 60:5 56:2 56:7 63:3 63:7 65:5 65:13 77:7 77:11 84:2 84:3 84:7 91:7 91:13 105:3 105:5 105:7 117:3 117:13 95:5 95:19 > logs/t_ideal.log 2>&1
python -u t_stab.py 130 > logs/t_stab.log 2>&1
python -u hook_latmin.py 0 1 120 7 9 60 > logs/hook_latmin.log 2>&1
