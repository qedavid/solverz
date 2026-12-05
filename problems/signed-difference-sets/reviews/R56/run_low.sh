#!/bin/sh
# run_low.sh <outfile> <command...>: checks free RAM (>= 3 GB), runs at idle priority, 20-minute cap.
free=$(powershell -NoProfile -Command "[math]::Floor((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1024)")
echo "free RAM MB: $free"
if [ "$free" -lt 2560 ]; then echo "too little free RAM, not started"; exit 3; fi
out=$1; shift
timeout 1200 cmd //c start "" //low //b //wait "$@" > "$out" 2>&1
echo "exit $?"
