param([string]$SharedPath)
$ErrorActionPreference = 'Stop'
if ($SharedPath) {
    & (Join-Path $PSScriptRoot 'Use-SharedMathlib.ps1') -SharedPath $SharedPath
} elseif (Test-Path -LiteralPath (Join-Path $PSScriptRoot '.lake/package-overrides.json')) {
    & (Join-Path $PSScriptRoot 'Use-SharedMathlib.ps1')
}
& python (Join-Path $PSScriptRoot 'scripts/check.py')
if ($LASTEXITCODE -ne 0) { throw 'Lean verification failed.' }
