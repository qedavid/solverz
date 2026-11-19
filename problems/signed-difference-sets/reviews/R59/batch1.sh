#!/bin/bash
# own exact orbit search on H91 rows with F2's claimed group (gens), 1200 s per row
cd "$(dirname "$0")"
while read id v k lam fH gens; do
  echo -n "$id " >> rows_os.tsv
  timeout 1200 nice -n 10 python osearch.py rows_os.tsv $v $k $lam $fH $gens > /dev/null 2>&1 || echo "$v,$k,$lam	$fH	TIMEOUT/ERR" >> rows_os.tsv
done <<'L'
N33423 351 200 4 39 4,7
N33424 351 200 4 39 4,7
N59393 459 228 32 51 4,7
N16719 255 199 3 85 3
N16735 255 215 19 85 3
N11613 217 144 10 31 5
N11629 217 160 26 31 5
N3475 127 99 25 127 19,22
N45481 403 364 220 403 2
N51500 429 421 21 143 5
N39823 381 149 1 127 19,22
N39838 381 176 28 127 19,22
N61102 464 443 2 116 7
N21482 285 237 41 95 7
N21489 285 245 49 95 7
N3079 121 81 12 121 12
N36164 363 281 80 121 12
N36198 363 302 101 121 12
N59261 459 104 4 3,51 4,5
N69041 495 199 3 3,33 4,7
N11930 221 125 25 221 5
N55116 442 148 48 221 5
N55154 442 298 198 221 5
N57852 451 324 224 451 5
L
echo DONE >> rows_os.tsv
