#!/bin/bash
# Provenance: rerun O3's final binary (tower_v11.exe, read-only use) on the kills that came from older binaries.
E="problems/signed-difference-sets/scratch/ideator/2026-11-17-deeper/O3-engines/bin/tower_v11.exe"
O="problems/signed-difference-sets/scratch/parallel/round2/H90/v11_rerun.out"
run() { echo "$1 $(nice -n 10 "$E" --mods $2 --k $3 --lam $4 --time $5 --general --scanfrac 1.0 --scan 5000000 | grep RESULT)" >> "$O"; }
run N2447 6,18 92 56 60
run N6058 2,2,40 150 50 60
run N6059 2,4,20 150 50 60
run N16153 5,50 244 144 60
run N18749 2,2,66 249 24 60
run N22058 12,24 200 100 120
run N44979 2,2,10,10 372 272 900
echo V11-DONE >> "$O"
