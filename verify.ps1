param([string]$Lean = "lean")
$ErrorActionPreference = "Stop"
python -B (Join-Path $PSScriptRoot "verify.py") --lean $Lean
if ($LASTEXITCODE -ne 0) { throw "Verification failed" }
