#!/bin/sh
# exact vs float divlift on every COMPUTE kill that has a lattice step (t <= 14)
cd "$(dirname "$0")"
for args in "5 11 1 21" "5 11 1 147" "5 11 1 1183" "8 257 17 9019" "8 257 255 4213" "9 57 7 2311" "9 171 511 1279" "9 513 7 55493" "13 2731 8191 20479" "14 16385 16383 17555" "4 1 15 453"; do
  tag=$(echo $args | tr ' ' '_')
  python run_exact.py float $args > ex_float_$tag.out 2>&1
  python run_exact.py exact $args > ex_exact_$tag.out 2>&1
done
echo ALLDONE > ex_done.flag
