param([string]$pattern = "4-ant|cmp_batch|cmp1|row_batch|row_pass2|t_row|t_ideal|t_stab|t_basic|a4_rows|hook_|variants|spot_|check_sets", [switch]$kill)
Get-CimInstance Win32_Process -Filter "Name like 'python%'" | Where-Object { $_.CommandLine -match $pattern } | ForEach-Object {
  "{0} {1} MB {2}" -f $_.ProcessId, [int]($_.WorkingSetSize/1MB), $_.CommandLine
  if ($kill) { Stop-Process -Id $_.ProcessId -Force }
}
