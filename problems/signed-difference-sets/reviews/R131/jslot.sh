#!/bin/sh
# Builds Johnson's package copy (proj/) module by module in import order (closure.txt), each module admitted through the
# shared slots exactly as scratch/lean-slot.sh admits a job (same mutex, job files, 4 GB reserve, heavy rule), then
# `lake build --wfail <Module>` by jbuild.ps1 (watchdog). A module whose local import failed is skipped.
# Usage: sh jslot.sh <closure.txt> <owner> [declared peak GB, default 4]   -> results.tsv, logs/
CLOSURE="$1"; OWNER="$2"; DECLGB="${3:-4}"
J=/f/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/johnson-check
D=/f/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch
S="$D/lean.slots"; MAXJOBS=6; RESERVE=4096; HEAVY=8192
RES="$J/results.tsv"; touch "$RES"
free_mb() { powershell -NoProfile -Command '[int]((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1KB)'; }
key_of() { case "$1" in env) echo "$(basename "$(dirname "$2")")/$(basename "$2")";; *) echo "$(echo "$2" | tr . /).";; esac; }
admit() { # $1 peak MB; writes $ME (same format as lean-slot.sh), mode env so other jobs' accounting finds our lean processes
  PEAK=$1; ME="$S/job.$$"
  while :; do
    find "$S/.admit" -maxdepth 0 -mmin +2 -exec rmdir {} \; 2>/dev/null
    if mkdir "$S/.admit" 2>/dev/null; then
      for j in "$S"/job.* "$S"/wait.*; do [ -e "$j" ] || continue; kill -0 "${j##*.}" 2>/dev/null || rm -f "$j"; done
      n=0; heavy=0; excl=0; pend=0; ws=$(powershell -NoProfile -File "$D/lean-ws.ps1")
      for j in "$S"/job.*; do [ -e "$j" ] || continue; n=$((n + 1))
        read -r p h x _o m t _tm e < "$j"; [ "$h" = 1 ] && heavy=1; [ "$x" = 1 ] && excl=1
        [ -n "$e" ] || e=$((p * 1024))
        used=$(printf '%s\n' "$ws" | grep -F "$(key_of "$m" "$t")" | awk -F'\t' '{ s += $1 } END { print s + 0 }')
        [ "$e" -gt "$used" ] && pend=$((pend + e - used)); done
      [ -d "$D/lean.lock" ] && n=$((n + 1))
      fr=$(( $(free_mb) - pend )); h=0; [ "$PEAK" -ge "$HEAVY" ] && h=1
      ok=1
      [ "$excl" = 1 ] && ok=0
      ls "$S"/wait.* >/dev/null 2>&1 && ok=0
      [ "$n" -ge "$MAXJOBS" ] && ok=0
      [ $((fr - PEAK)) -lt "$RESERVE" ] && ok=0
      [ "$h" = 1 ] && { [ "$n" -gt 1 ] || [ "$heavy" = 1 ]; } && ok=0
      [ "$heavy" = 1 ] && [ "$n" -ge 2 ] && ok=0
      if [ "$ok" = 1 ]; then
        echo "$(( (PEAK + 1023) / 1024 )) $h 0 $OWNER env $J/proj $(date +%H:%M) $PEAK" > "$ME"; rmdir "$S/.admit"; return 0
      fi
      rmdir "$S/.admit"
    fi
    sleep 20
  done
}
trap 'rm -f "$S/job.$$"' EXIT; trap 'rm -f "$S/job.$$"; exit 143' INT TERM
FAILED=" "
while IFS="$(printf '\t')" read -r MOD FILE _SIZE; do
  [ -n "$MOD" ] || continue
  if awk -F'\t' -v m="$MOD" '$1 == m && $2 == "ok" { f = 1 } END { exit !f }' "$RES"; then continue; fi
  deps=$(grep -oE '^\s*(public )?import [A-Za-z0-9_.]+' "$J/proj/$FILE" | awk '{print $NF}')
  skip=""; for d in $deps; do case "$FAILED" in *" $d "*) skip="$d";; esac; done
  if [ -n "$skip" ]; then printf '%s\tskipped\timport %s failed\n' "$MOD" "$skip" >> "$RES"; FAILED="$FAILED$MOD "; continue; fi
  admit $((DECLGB * 1024))
  line=$(powershell -NoProfile -File "$J/jbuild.ps1" -Module "$MOD" 2>&1 | tr -d '\r' | head -1)
  rm -f "$ME"
  case "$line" in *"exit 0,"*) st=ok;; *) st=FAILED; FAILED="$FAILED$MOD ";; esac
  printf '%s\t%s\t%s\t%s\n' "$MOD" "$st" "$(date +%H:%M)" "$line" >> "$RES"
done < "$CLOSURE"
echo "done: $(grep -c "	ok	" "$RES") ok, $(grep -c "	FAILED	" "$RES") failed, $(grep -c "	skipped	" "$RES") skipped"
