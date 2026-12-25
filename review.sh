#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake build C71
mkdir -p .lake/review
lake env lean Audit.lean > .lake/review/audit.log
python3 verify.py .lake/review/audit.log
