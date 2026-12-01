# Memory sampler for Lean build / leanchecker runs (Phase 5 clean check).
# Samples every -IntervalMs all processes named lean, lake, leanchecker*, lean4lean, nanoda_bin, leanexport
# and writes one CSV line per sample: time, n_procs, sum WorkingSet (MB), sum PrivateBytes (MB),
# max single-process WorkingSet (MB), max single-process PeakWorkingSet (MB), system free physical (MB).
# Stops when the file -StopFile exists; then writes a JSON summary to -Out + ".summary.json".
param([string]$Out, [string]$StopFile, [int]$IntervalMs = 1000)
[System.Threading.Thread]::CurrentThread.CurrentCulture = [System.Globalization.CultureInfo]::InvariantCulture
$names = @('lean','lake','leanchecker','leanchecker-paranoid','lean4lean','nanoda_bin','leanexport')
"time,n_procs,sum_ws_mb,sum_private_mb,max_ws_mb,max_peak_ws_mb,sys_free_mb,proc_list" | Out-File -FilePath $Out -Encoding ascii
$mx = @{ sum_ws_mb = 0.0; sum_private_mb = 0.0; max_ws_mb = 0.0; max_peak_ws_mb = 0.0; min_sys_free_mb = 1e12; n = 0; t_sum_ws = '' ; proc_at_max = ''}
while (-not (Test-Path $StopFile)) {
  $ps = Get-Process -Name $names -ErrorAction SilentlyContinue
  $sws = 0.0; $spr = 0.0; $mws = 0.0; $mpk = 0.0; $lst = @()
  foreach ($p in $ps) {
    $ws = $p.WorkingSet64 / 1MB; $pr = $p.PrivateMemorySize64 / 1MB; $pk = $p.PeakWorkingSet64 / 1MB
    $sws += $ws; $spr += $pr
    if ($ws -gt $mws) { $mws = $ws }
    if ($pk -gt $mpk) { $mpk = $pk }
    $lst += ("{0}:{1}:{2:F0}" -f $p.Name, $p.Id, $ws)
  }
  $free = (Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory / 1KB
  $t = Get-Date -Format 'yyyy-MM-dd HH:mm:ss'
  ("{0},{1},{2:F1},{3:F1},{4:F1},{5:F1},{6:F1},{7}" -f $t, @($ps).Count, $sws, $spr, $mws, $mpk, $free, ($lst -join ' ')) | Out-File -FilePath $Out -Append -Encoding ascii
  $mx.n += 1
  if ($sws -gt $mx.sum_ws_mb) { $mx.sum_ws_mb = $sws; $mx.t_sum_ws = $t; $mx.proc_at_max = ($lst -join ' ') }
  if ($spr -gt $mx.sum_private_mb) { $mx.sum_private_mb = $spr }
  if ($mws -gt $mx.max_ws_mb) { $mx.max_ws_mb = $mws }
  if ($mpk -gt $mx.max_peak_ws_mb) { $mx.max_peak_ws_mb = $mpk }
  if ($free -lt $mx.min_sys_free_mb) { $mx.min_sys_free_mb = $free }
  Start-Sleep -Milliseconds $IntervalMs
}
$mx | ConvertTo-Json | Out-File -FilePath ($Out + '.summary.json') -Encoding ascii
