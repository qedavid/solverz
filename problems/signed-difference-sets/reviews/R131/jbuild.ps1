# lean-build.ps1 for Johnson's package copy (scratch/johnson-check/proj): `lake build <Module>` (warnings allowed; variant B), process tree at
# below-normal priority, killed if it passes MaxGB or free RAM drops under MinFreeGB. Prints elapsed time and peak.
param(
    [Parameter(Mandatory)] [string] $Module,
    [double] $MaxGB = 20,
    [double] $MinFreeGB = 4
)
$root = Join-Path $PSScriptRoot 'proj'
$env:ELAN_HOME = 'F:\WIN_DATA\lean\elan'
$env:PATH = 'F:\WIN_DATA\lean\elan\bin;' + $env:PATH
$log = Join-Path $PSScriptRoot "logs\build-$Module.log"
New-Item -ItemType Directory -Force (Join-Path $PSScriptRoot 'logs') | Out-Null

function Get-Tree([int] $RootId) {
    $all = Get-CimInstance Win32_Process | Select-Object ProcessId, ParentProcessId
    $ids = @($RootId); $frontier = @($RootId)
    while ($frontier.Count) {
        $next = @($all | Where-Object { $frontier -contains $_.ParentProcessId } | ForEach-Object ProcessId)
        $ids += $next; $frontier = $next
    }
    $ids | ForEach-Object { Get-Process -Id $_ -ErrorAction SilentlyContinue }
}

$proc = Start-Process -FilePath 'lake' -ArgumentList @('build', $Module) `
    -WorkingDirectory $root -NoNewWindow -PassThru -RedirectStandardOutput $log -RedirectStandardError "$log.err"
$null = $proc.Handle  # cache the handle, else ExitCode stays empty after exit
$timer = [Diagnostics.Stopwatch]::StartNew()
$peak = 0.0; $killed = $null
while (-not $proc.HasExited) {
    $tree = @(Get-Tree $proc.Id)
    foreach ($p in $tree) { try { $p.PriorityClass = 'BelowNormal' } catch {} }
    $gb = ($tree | Measure-Object WorkingSet64 -Sum).Sum / 1GB
    $peak = [math]::Max($peak, $gb)
    $free = (Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory / 1MB
    $minFree = if ($timer.Elapsed.TotalMinutes -gt 20) { [math]::Min($MinFreeGB, 2) } else { $MinFreeGB }
    if ($gb -gt $MaxGB -or $free -lt $minFree) {
        $killed = 'KILLED at {0:N1} GB used, {1:N1} GB free' -f $gb, $free
        & taskkill /F /T /PID $proc.Id | Out-Null
        break
    }
    Start-Sleep -Milliseconds 1000
}
$proc.WaitForExit()
'{0}: exit {1}, {2:N0} s, peak {3:N2} GB {4}' -f $Module, $proc.ExitCode, $timer.Elapsed.TotalSeconds, $peak, $killed
