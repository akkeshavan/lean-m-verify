#!/usr/bin/env bash
# =====================================================================
#  build-demos.sh — verify that every source-language demo compiles.
#
#  This is the SDLC-side smoke test: it confirms that every .rs file
#  is well-formed Rust and every .c file is well-formed C.  The Lean
#  proof side is exercised by `lake build` (see examples/README.md).
# =====================================================================
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RUST_DIR="$HERE/rust"
C_DIR="$HERE/c"

echo "== Rust demos =="
for src in "$RUST_DIR"/*.rs; do
  name=$(basename "$src" .rs)
  echo "  - rustc $name.rs"
  # Compile each demo as a stand-alone library crate.
  rustc --edition=2021 --crate-type=lib \
        --emit=metadata \
        -o /tmp/lmv_demo_${name}.rmeta \
        "$src"
done

echo "== C demos =="
for src in "$C_DIR"/*.c; do
  name=$(basename "$src" .c)
  echo "  - clang $name.c"
  clang -std=c11 -c "$src" -o /tmp/lmv_demo_${name}.o
done

echo
echo "All demos compile.  Run 'lake build LeanMVerify.TheoremProver'"
echo "and 'lake build LeanMVerify.BumpAllocator' to verify the IR proofs."
