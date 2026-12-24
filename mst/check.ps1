# Run from PowerShell with ./check.ps1 or use the Lake commands in README.md.
$ErrorActionPreference = 'Stop'
$previousPath = $env:PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    $bin = Join-Path $PSScriptRoot '../../.lean-tools/lean-4.24.0-windows/bin'
    if (Test-Path -LiteralPath (Join-Path $bin 'lake.exe') -PathType Leaf) {
        $env:PATH = (Resolve-Path -LiteralPath $bin).Path + [IO.Path]::PathSeparator + $env:PATH
    }
    & lake build
    if ($LASTEXITCODE -ne 0) { throw 'Lake build failed.' }
    & lake env lean Audit.lean
    if ($LASTEXITCODE -ne 0) { throw 'Lean proof audit failed.' }
}
finally {
    $env:PATH = $previousPath
    Pop-Location
}
