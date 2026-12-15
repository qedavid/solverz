#!/bin/sh
# wait for inject_run.py to finish, then run bf_run.py (one thread at a time besides ind_run.py)
cd "$(dirname "$0")"
while powershell -NoProfile -Command "if (Get-CimInstance Win32_Process | Where-Object { \$_.CommandLine -like '*inject_run.py*' }) { exit 0 } else { exit 1 }"; do sleep 30; done
nice -n 10 python bf_run.py > bf_run.log 2>&1
