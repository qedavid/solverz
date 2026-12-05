#!/bin/sh
# Elaborates one file with `lake env lean` in proj/ (Johnson's package copy), admitted as in jslot.sh.
# Usage: sh jenv.sh <file.lean> <owner> [declared peak GB, default 6]   -> <file>.out next to the file
J=/f/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/johnson-check
D=/f/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch
S="$D/lean.slots"; MAXJOBS=6; RESERVE=4096; HEAVY=8192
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
FILE="$1"; OWNER="$2"; DECLGB="${3:-6}"
trap 'rm -f "$S/job.$$"' EXIT; trap 'rm -f "$S/job.$$"; exit 143' INT TERM
admit $((DECLGB * 1024))
OUT="${FILE%.lean}.out"; WIN=$(cygpath -w "$FILE")
export ELAN_HOME=/f/WIN_DATA/lean/elan PATH=/f/WIN_DATA/lean/elan/bin:$PATH
powershell -NoProfile -File "$D/lean-ws.ps1" -Watch "$(basename "$FILE")" -Out "$J/peak.$$" & SAMPLER=$!
start=$(date +%s)
(cd "$J/proj" && nice -n 10 lake env lean -DwarningAsError=true -DautoImplicit=false "$WIN" > "$OUT" 2>&1; echo "exit $?" >> "$OUT")
kill "$SAMPLER" 2>/dev/null
echo "elapsed $(( $(date +%s) - start )) s, peak $(tr -d '\r' < "$J/peak.$$" 2>/dev/null) MB" >> "$OUT"; rm -f "$J/peak.$$"
tail -3 "$OUT"
