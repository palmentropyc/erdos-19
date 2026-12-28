#!/bin/sh
set -eu

# Reproduce all constructive and independent verifications for Erdős Problem #19.
# Uses PYTHON if set; otherwise prefers a local virtualenv if available, else python3.
if [ -n "${PYTHON:-}" ]; then
  PY="$PYTHON"
elif [ -x "../../../.venv/bin/python" ]; then
  PY="../../../.venv/bin/python"
else
  PY="python3"
fi

echo "Using Python: $PY"
echo "=== Method 1: Constructive verifier (pure stdlib) ==="
"$PY" verify_constructive.py

echo "=== Method 2: Independent auditor (stdlib + optional PySAT/OR-Tools) ==="
"$PY" verify_independent.py

echo "=== All checks passed ==="
