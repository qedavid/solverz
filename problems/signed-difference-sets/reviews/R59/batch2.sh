#!/bin/bash
# own exact orbit search, larger candidate cap (1.5e9), 3600 s per row, on the rows batch1 cut
cd "$(dirname "$0")"
while read id v k lam fH gens; do
  echo -n "$id " >> rows_os2.tsv
  timeout 3600 nice -n 10 python osearch.py rows_os2.tsv $v $k $lam $fH $gens 1500000000 > /dev/null 2>&1 || echo "$v,$k,$lam	$fH	TIMEOUT/ERR" >> rows_os2.tsv
done <<'L'
N11629 217 160 26 31 5
N69041 495 199 3 3,33 4,7
N61102 464 443 2 116 7
N36198 363 302 101 121 12
N36164 363 281 80 121 12
L
echo DONE >> rows_os2.tsv
