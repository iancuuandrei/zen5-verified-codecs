param([string]$Library='as64_astra.so', [string]$Output='compatibility.json')
$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
New-Item -ItemType Directory -Force -Path 'tmp','tmp\cross' | Out-Null
$env:TEMP=$env:TMP=$env:TMPDIR=(Resolve-Path .\tmp).Path
$base=(Resolve-Path '..\..\competitors\astra_lean').Path
$env:ELAN_TOOLCHAIN=(Get-Content "$base\lean-toolchain" -Raw).Trim()
$env:LEAN_PATH="$base\.lake\build\lib\lean"
$env:Path="$(Split-Path (elan which lean));$env:Path"
$checker="$base\.lake\build\bin\check.exe"
lean ExportBad.lean
if ($LASTEXITCODE) {throw 'Export of Lean negative cases failed'}
wsl.exe -d Ubuntu --cd "$PSScriptRoot" --exec bash -c 'export TMPDIR="$PWD/tmp" TMP="$PWD/tmp" TEMP="$PWD/tmp" PYTHONDONTWRITEBYTECODE=1; ulimit -c 0; python3 check_vectors.py "$1"' check $Library
if ($LASTEXITCODE) {throw 'C++ compatibility checks failed'}
$manifest=Get-Content tmp\emitted.json -Raw | ConvertFrom-Json
$passed=0
foreach ($item in $manifest.emitted) {
    $source="tmp\cross\$($item.file)"
    $target="$source.bin"
    if ((Get-FileHash $source -Algorithm SHA256).Hash -ne $item.sha256) {throw "Changed frame $source"}
    & $checker decode $source $target
    if ($LASTEXITCODE) {throw "Lean rejected $source"}
    $actual=[IO.File]::ReadAllBytes((Resolve-Path $target))
    $wanted=[IO.File]::ReadAllBytes("$base\$($item.plain)")
    if (![System.Linq.Enumerable]::SequenceEqual[byte]($wanted,$actual)) {throw "Lean mismatch on $source"}
    $passed++
}
if ($passed -ne 57) {throw 'Missing a cross-decode'}
$manifest | Add-Member -NotePropertyName lean_decoded -NotePropertyValue $passed
$manifest | Add-Member -NotePropertyName lean_version -NotePropertyValue $env:ELAN_TOOLCHAIN
$manifest | Add-Member -NotePropertyName check_exe_sha256 -NotePropertyValue ((Get-FileHash $checker).Hash.ToLowerInvariant())
$manifest | ConvertTo-Json -Depth 6 | Set-Content -Encoding utf8NoBOM $Output
Write-Output "Lean decoded and byte-compared $passed/57 C++ frames across levels 1, 3 and 6."
