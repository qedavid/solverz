#!/bin/bash
# queue3.sh (thread A): waits for the running t_stab, then the high-rank checks
cd "problems/signed-difference-sets/scratch/parallel/4-ant"
while powershell -ExecutionPolicy Bypass -File ps_mine.ps1 -pattern "t_stab" | grep -q python; do sleep 10; done
python -u spot_ideals.py 0 1 150 2 17 60 14 > logs/spot.log 2>&1
python -u hook_latmin.py 0 1 100 5 9 60 16 > logs/hook_latmin.log 2>&1
python -u spot_ideals.py 0 1 150 2 9 60 > logs/spot2.log 2>&1
python -u t_stab.py 60 > logs/t_stab.log 2>&1
