#!/bin/bash
# tower2-only rows: independent tower (both signs)
cd "$(dirname "$0")"
for args in "N6058 160 150 50 5 1 2,2,2" "N20958 280 252 56 7 1 8" "N1824 96 66 30 3 1 4,4" "N16721 255 200 100 5 1 17"; do
  set -- $args; id=$1; shift
  s=$(date +%s)
  o=$(timeout 7200 ./indep/tower.exe "$@" 20000000000 both 2>&1 | tr '\n' ' ')
  echo "$id $* :: $o :: $(( $(date +%s) - s ))s" >> big.out
done
