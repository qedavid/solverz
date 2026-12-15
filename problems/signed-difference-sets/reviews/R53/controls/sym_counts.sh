#!/bin/sh
# Exact counts of SDS with M-fixed contraction, my engine (levels mode), against the join's sym_count.out
IND=../ind/ind12.exe
for a in "30 3 39" "39 3 3,21" "68 4 2,42" "30 3 3,33" "50 14 4,20" "24 8 4,12" "24 8 2,2,12" "24 8 2,2,2,6"; do
  for f in "--nosym" ""; do
    r=$(timeout 900 $IND $a --all --levels $f --sec 800 | cut -f2,5 | sed 's/.*sols \([0-9]*\).*/\1/;s/^\(undecided\|none\).*/&/')
    echo "$a ${f:-sym} $r"
  done
done
