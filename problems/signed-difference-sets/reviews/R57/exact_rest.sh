#!/bin/sh
# Exact Fincke-Pohst, one row at a time (export -> exact_fp.py -> delete export). Output: exact_rest.out
while read -r line; do
  echo "$line" > ex_one.txt
  ./indep89d.exe export ex_one.txt ex_one.exp
  timeout 1800 python exact_fp.py ex_one.exp 3e6 >> exact_rest.out 2>> exact_rest.err || echo "$(echo $line | cut -d' ' -f1) TIMEOUT" >> exact_rest.out
  rm -f ex_one.exp
done < ex_rest3.txt
