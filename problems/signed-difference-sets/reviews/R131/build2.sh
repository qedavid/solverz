#!/bin/sh
# Johnson's package, throttled (the first run started ~14 Lean processes and exhausted the RAM): at most 2 worker
# threads (LEAN_NUM_THREADS), below normal priority, and a watchdog that stops the build if free RAM falls under 4 GB.
export ELAN_HOME=/f/WIN_DATA/lean/elan PATH=/f/WIN_DATA/lean/elan/bin:$PATH LEAN_NUM_THREADS=2
J=/f/WIN_DATA/lean/johnson
cd "$J/proj" || exit 1
echo "$(date +%H:%M:%S) build2 start" >> "$J/setup.log"
nice -n 10 lake build >> "$J/build2.log" 2>&1 &
B=$!
while kill -0 $B 2>/dev/null; do
  free=$(powershell -NoProfile -Command '[int]((Get-Counter "\Memory\Available MBytes").CounterSamples[0].CookedValue)')
  if [ "$free" -lt 4096 ]; then
    echo "$(date +%H:%M:%S) watchdog: free $free MB, build stopped" >> "$J/setup.log"
    powershell -NoProfile -Command "Get-CimInstance Win32_Process | Where-Object { \$_.CommandLine -like '*v4.33.0-rc1*' } | ForEach-Object { Stop-Process -Id \$_.ProcessId -Force }"
    break
  fi
  sleep 20
done
wait $B; echo "$(date +%H:%M:%S) build2 exit $?" >> "$J/setup.log"
