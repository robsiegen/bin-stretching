param(
    [string]$ProjectPath = $PSScriptRoot,
    [string]$SharedPath
)
$ErrorActionPreference = 'Stop'
$ProjectPath = (Resolve-Path -LiteralPath $ProjectPath).Path
$manifest = Get-Content -Raw -LiteralPath (Join-Path $ProjectPath 'lake-manifest.json') | ConvertFrom-Json
$overrideFile = Join-Path $ProjectPath '.lake/package-overrides.json'
$overrides = @()
if ($SharedPath) {
    $SharedPath = (Resolve-Path -LiteralPath $SharedPath).Path
    $lock = Get-Content -Raw -LiteralPath (Join-Path $SharedPath 'dependency-lock.json') | ConvertFrom-Json
    foreach ($package in $manifest.packages) {
        $locked = @($lock.packages | Where-Object name -EQ $package.name)
        if ($locked.Count -ne 1 -or $locked[0].rev -ne $package.rev) {
            throw "Shared revision does not match project: $($package.name)"
        }
        $packagePath = Join-Path $SharedPath $package.name
        if (-not (Test-Path -LiteralPath $packagePath)) {
            $packagePath = Join-Path $SharedPath "mathlib/.lake/packages/$($package.name)"
        }
        $overrides += [ordered]@{
            name = $package.name; scope = $package.scope; inherited = $package.inherited
            configFile = $package.configFile; manifestFile = $package.manifestFile
            type = 'path'; dir = $packagePath
        }
    }
} else {
    if (-not (Test-Path -LiteralPath $overrideFile)) {
        throw 'Supply -SharedPath to configure a shared dependency installation.'
    }
    $overrides = @((Get-Content -Raw -LiteralPath $overrideFile | ConvertFrom-Json).packages)
}
if ($overrides.Count -ne $manifest.packages.Count) { throw 'Package override count does not match the manifest.' }
foreach ($package in $manifest.packages) {
    $entry = @($overrides | Where-Object name -EQ $package.name)
    if ($entry.Count -ne 1 -or $entry[0].type -ne 'path') { throw "Missing or ambiguous override: $($package.name)" }
    $packagePath = $entry[0].dir
    if (-not [System.IO.Path]::IsPathRooted($packagePath)) { $packagePath = Join-Path $ProjectPath $packagePath }
    if (-not (Test-Path -LiteralPath $packagePath)) { throw "Missing shared package: $($package.name)" }
    $revision = & git -C $packagePath rev-parse HEAD
    if ($LASTEXITCODE -ne 0 -or $revision.Trim() -ne $package.rev) {
        throw "Checkout revision does not match manifest: $($package.name)"
    }
}
if ($SharedPath) {
    New-Item -ItemType Directory -Force -Path (Join-Path $ProjectPath '.lake') | Out-Null
    [ordered]@{ schemaVersion = '1.3.0'; packages = $overrides } |
        ConvertTo-Json -Depth 20 | Set-Content -Encoding utf8 -LiteralPath $overrideFile
}
Write-Output "Validated $($overrides.Count) shared packages at the pinned revisions."
