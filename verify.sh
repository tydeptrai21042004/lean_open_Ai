#!/usr/bin/env bash
# V101 reproducible source build, strict theorem gate and offline export.
# Usage: ./verify.sh build | verify | bundle /absolute/path.tar.gz | offline-build | offline-verify
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
cd "$ROOT"
MODE=${1:-verify}
case "$MODE" in build|verify|bundle|offline-build|offline-verify) ;; *) echo "Usage: $0 {build|verify|bundle OUTPUT.tar.gz|offline-build|offline-verify}" >&2; exit 64;; esac
if [[ "$MODE" == bundle && $# != 2 ]]; then echo 'bundle requires an output archive path' >&2; exit 64; fi
if [[ -d "$ROOT/.offline-toolchain/bin" ]]; then
  export PATH="$ROOT/.offline-toolchain/bin:$PATH"
  export LEAN_SYSROOT="$ROOT/.offline-toolchain"
fi
OFFLINE=0
if [[ "$MODE" == offline-* ]]; then OFFLINE=1; fi
if (( OFFLINE )); then
  if [[ ! -x .offline-toolchain/bin/lean || ! -x .offline-toolchain/bin/lake || ! -f lake-manifest.json || ! -d .lake/packages/mathlib ]]; then
    echo 'OFFLINE BLOCKED: use a populated bundle, not the source ZIP.' >&2; exit 2
  fi
elif ! command -v lean >/dev/null || ! command -v lake >/dev/null; then
  if ! command -v elan >/dev/null; then echo 'BLOCKED: install elan (https://github.com/leanprover/elan) first.' >&2; exit 2; fi
  elan toolchain install "$(tr -d '\r\n' < lean-toolchain)"
fi
command -v lean >/dev/null && command -v lake >/dev/null || { echo 'BLOCKED: Lean/Lake missing.' >&2; exit 2; }
command -v python3 >/dev/null || { echo 'BLOCKED: Python 3 is needed for the revision and axiom audit.' >&2; exit 2; }
PIN=$(tr -d '\r\n' < lean-toolchain)
LEAN_VERSION=$(lean --version)
printf '%s\n' "$LEAN_VERSION"
# Official Lean output displays e.g. 'version 4.36.0-rc1,'.
EXPECTED=${PIN##*:v}
if [[ "$LEAN_VERSION" != *"version $EXPECTED,"* && "$LEAN_VERSION" != *"version $EXPECTED "* ]]; then
  echo "BLOCKED: expected $PIN, got $LEAN_VERSION" >&2; exit 2
fi
if (( ! OFFLINE )); then
  if [[ ! -f lake-manifest.json ]]; then lake update; fi
fi
# Fail closed on an absent/mismatched direct dependency, never replace the pin.
python3 - <<'PY'
import json, pathlib, re, sys, subprocess
p = pathlib.Path('lake-manifest.json')
if not p.exists(): sys.exit('BLOCKED: missing lockfile')
manifest=json.loads(p.read_text())
pin=re.search(r'^rev\s*=\s*"([0-9a-f]+)"',pathlib.Path('lakefile.toml').read_text(),re.M).group(1)
rows=[x for x in manifest.get('packages',[]) if x.get('name')=='mathlib']
if len(rows)!=1 or rows[0].get('rev')!=pin: sys.exit(f'BLOCKED: Mathlib lock revision differs from {pin}')
# A manifest alone is not evidence of the checked-out source revision.
for row in manifest.get('packages', []):
    if row.get('type') != 'git': continue
    path = pathlib.Path('.lake/packages') / row['name']
    try:
        head = subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'], text=True).strip()
        status = subprocess.check_output(['git','-C',str(path),'status','--porcelain','--untracked-files=no'], text=True).strip()
    except (OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f'BLOCKED: cannot inspect dependency {path}: {exc}')
    if head != row.get('rev') or status:
        sys.exit(f'BLOCKED: dependency {path} is modified or at an unexpected revision')
print('LOCKED GIT CHECKOUTS MATCH MANIFEST (tracked files).')
PY
if (( ! OFFLINE )); then
  # Cache is optional: compile from source if the cache server is unavailable.
  if ! lake exe cache get; then echo 'WARNING: cache fetch failed; attempting source build.' >&2; fi
fi
# Offline modes skip update/cache; a complete bundle should need no fetching.
# To enforce absence of network at OS level, run the offline command with
# networking disabled (or in an isolated network namespace).
mkdir -p .verification
lake build 2>&1 | tee .verification/build.log
lake env lean OpenAI086Whole.lean 2>&1 | tee .verification/whole.log
if grep -Eiq "declaration uses .sorry.|sorryAx" .verification/build.log .verification/whole.log; then
  echo 'FAILED: placeholder proof dependency detected in build/audit output.' >&2; exit 3
fi
echo 'SOURCE BUILD PASSED; this alone does not certify the paper.'
if [[ "$MODE" == bundle ]]; then
  SYSROOT=$(lean --print-prefix)
  OUT=$(python3 -c 'import pathlib,sys; print(pathlib.Path(sys.argv[1]).resolve())' "$2")
  if [[ "$OUT" == "$ROOT"/* || "$OUT" == "$ROOT" ]]; then echo 'Place bundle outside the project directory.' >&2; exit 64; fi
  if [[ ! -d "$SYSROOT/bin" || ! -x "$SYSROOT/bin/lean" ]]; then echo 'BLOCKED: Lean sysroot unavailable.' >&2; exit 2; fi
  STAGE=$(mktemp -d)
  trap 'rm -rf "$STAGE"' EXIT
  mkdir "$STAGE/project"
  # Preserve sources, manifest, package checkouts (including Git metadata),
  # and compiled artifacts. Avoid copying the old embedded toolchain twice.
  tar --exclude='./.offline-toolchain' --exclude='./.git' -cf - . | tar -xf - -C "$STAGE/project"
  cp -aL "$SYSROOT" "$STAGE/project/.offline-toolchain"
  tar -C "$STAGE" -czf "$OUT" project
  printf 'OFFLINE BUNDLE EXPORTED: %s\n' "$OUT"
  echo 'Test offline-build with networking disabled on a compatible OS/architecture. This is not a proof certificate.'
  exit 0
fi
if [[ "$MODE" == build || "$MODE" == offline-build ]]; then exit 0; fi
# A real theorem must exist, with the exact no-premise type. Checking only
# axioms of a conditional theorem would not establish its hypotheses.
GATE=$(mktemp --suffix=.lean)
trap 'rm -f "$GATE"' EXIT
cat > "$GATE" <<'LEAN'
import OpenAI086
 theorem v101VerificationGate : OpenAI086.V41FullMainGoal :=
   OpenAI086.Theorem1_1_Proved
#print axioms v101VerificationGate
LEAN
if ! lake env lean "$GATE" 2>&1 | tee .verification/main.log; then
  echo 'MAIN THEOREM NOT VERIFIED: declaration absent, type mismatch or compilation failure.' >&2; exit 4
fi
python3 - <<'PY'
import re, pathlib, sys
s=pathlib.Path('.verification/main.log').read_text()
if 'sorryAx' in s: sys.exit('FAILED: sorryAx')
m=re.search(r'v101VerificationGate[^\n]*depends on axioms:\s*\[([^\]]*)\]',s,re.S)
if m:
    names={a.strip() for a in m.group(1).split(',') if a.strip()}
    extra=names-{'propext','Classical.choice','Quot.sound'}
    if extra: sys.exit('FAILED: unexpected axioms: '+', '.join(sorted(extra)))
elif not re.search(r'v101VerificationGate[^\n]*(does not depend on any axioms|has no axioms)',s):
    sys.exit('FAILED: could not parse final theorem axiom report')
print('MAIN THEOREM GATE PASSED (relative to the current V41FullMainGoal definition).')
PY
# A main-theorem pass does not imply proof of every individual paper item.
