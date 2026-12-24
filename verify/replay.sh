#!/usr/bin/env bash
# One-command replay for the Hayat-Khan Problem 5.1 release.
# Compiles the C++ census into a temporary directory (no binaries in repo),
# runs the exact Python verifier, and checks the Lean 4 kernel proof.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/.." && pwd)"
cd "$REPO"

export PYTHONDONTWRITEBYTECODE=1

echo "=== [1/2] Exact Python verifier + freshly compiled C++ census ==="
python3 -B verify/exact_verify.py

echo ""
echo "=== [2/2] Lean 4 kernel certificate (lean/HayatKhanTricyclic.lean) ==="
LEAN_BIN="${LEAN_BIN:-}"
if [ -z "$LEAN_BIN" ]; then
    if command -v lean >/dev/null 2>&1; then
        LEAN_BIN="$(command -v lean)"
    elif [ -x "$HOME/.elan/bin/lean" ]; then
        LEAN_BIN="$HOME/.elan/bin/lean"
    fi
fi
if [ -z "$LEAN_BIN" ]; then
    echo "ERROR: Lean 4 toolchain not found on PATH or at \$HOME/.elan/bin/lean" >&2
    exit 1
fi
"$LEAN_BIN" --version
"$LEAN_BIN" lean/HayatKhanTricyclic.lean
echo "Lean 4 pure-kernel verification: PASS"
echo ""
echo "ALL CHECKS PASSED."
