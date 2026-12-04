#!/bin/sh
# when the theorem-free pass is done, retry its undecided rows (fibre blow-ups) with --levels
until [ $(cat nothm_ind.tsv | wc -l) -ge 45 ]; do sleep 15; done
(echo "id	key"; awk -F'\t' '$3!="none" && $3!="exists" && $4!~/partial join not empty/ {print $1"\t"$2}' nothm_ind.tsv) > nothm_levels_rows.tsv
IND_EXE="problems/signed-difference-sets/scratch/parallel/3-join/ind/ind12.exe" python run.py nothm_levels_rows.tsv nothm_levels_ind.tsv 200 1 --nothm --levels --listsec 80
