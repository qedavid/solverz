#!/bin/sh
# Wait for >= 8 GB free RAM, then elaborate Batch11.lean at below-normal priority.
export ELAN_HOME="F:/WIN_DATA/lean/elan" PATH="/f/WIN_DATA/lean/elan/bin:$PATH"
OUT="$(pwd -W)/batch11.out"
while :; do
  free=$(powershell -NoProfile -Command '[int]((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1MB*1000)')
  [ "$free" -ge 8000 ] && break
  echo "$(date +%H:%M:%S) free ${free} MB, waiting" >> wait.log
  sleep 60
done
echo "$(date +%H:%M:%S) start, free ${free} MB" >> wait.log
F="$(pwd -W)/Batch11.lean"
cd /f/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets
start=$(date +%s)
cmd //c "start /belownormal /wait /b lake env lean $F > $OUT 2>&1"
echo "exit $? after $(( $(date +%s) - start )) s" >> "$OUT"
