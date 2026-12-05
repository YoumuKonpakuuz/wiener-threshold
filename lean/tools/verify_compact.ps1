param(
    [string] $LeanBin,
    [string] $PythonExe = 'python'
)

$ErrorActionPreference = 'Stop'
if ($LeanBin) {
    $env:Path = "$LeanBin;$env:Path"
}

$project = Split-Path -Parent $PSScriptRoot
Push-Location $project
try {
    New-Item -ItemType Directory -Force evidence | Out-Null
    $version = & lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.28\.0,') {
        throw "Expected Lean 4.28.0. Received $version"
    }
    @($version, (& lake --version), (Get-Content lean-toolchain)) | Set-Content -Encoding utf8 evidence/environment.log
    Set-Content -Encoding utf8 evidence/exit-codes.txt -Value @()

    function Invoke-Verification([string] $Log, [string] $Program, [string[]] $Arguments) {
        & $Program @Arguments *> (Join-Path 'evidence' $Log)
        $code = $LASTEXITCODE
        "$Program $($Arguments -join ' ') | $code" | Tee-Object -FilePath evidence/exit-codes.txt -Append
        if ($code -ne 0) {
            Get-Content -Encoding utf8 (Join-Path 'evidence' $Log) -Tail 40
            throw "$Program failed with exit code $code"
        }
    }

    Invoke-Verification 'lake-build.log' 'lake' @('build')
    Invoke-Verification 'Audit.log' 'lake' @('env', 'lean', 'Audit.lean')
    Invoke-Verification 'leanchecker.log' 'lake' @('env', 'leanchecker', '-v', 'Wiener')
    Invoke-Verification 'route-export.log' 'lake' @('env', 'lean', 'RouteAudit.lean')
    Invoke-Verification 'route-audit.log' $PythonExe @('-B', 'tools/audit_routes.py')
} finally {
    Pop-Location
}
