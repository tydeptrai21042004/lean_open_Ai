#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
bash verify.sh build
python3 scripts/audit_requested_axioms.py
