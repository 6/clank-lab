#!/bin/sh
# Pinned toolchain and official Mathlib oleans for the imports of GridGonality/Defs.lean.
set -eu
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
if ! command -v lake >/dev/null 2>&1; then
  case "$(uname -m)" in aarch64|x86_64) arch=$(uname -m);; *) exit 1;; esac
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT HUP INT TERM
  curl -fsSL --retry 3 \
    "https://github.com/leanprover/elan/releases/download/v4.2.4/elan-$arch-unknown-linux-gnu.tar.gz" \
    -o "$tmp/elan.tar.gz"
  tar xzf "$tmp/elan.tar.gz" -C "$tmp"
  "$tmp/elan-init" -y --no-modify-path --default-toolchain none
fi
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake exe cache get \
  Mathlib.Algebra.BigOperators.Field \
  Mathlib.Algebra.BigOperators.Fin \
  Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.Order.BigOperators.Ring.Finset \
  Mathlib.Algebra.Order.Field.Rat \
  Mathlib.Combinatorics.SimpleGraph.Hasse \
  Mathlib.Combinatorics.SimpleGraph.Metric \
  Mathlib.Combinatorics.SimpleGraph.Prod \
  Mathlib.Data.Fintype.BigOperators \
  Mathlib.Data.Fintype.Lattice \
  Mathlib.Data.Int.LeastGreatest \
  Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Linarith \
  Mathlib.Tactic.NormNum \
  Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Ring
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = \
  5ed2965256430c3649e86755f9576b54eca72435
test "$(cat lean-toolchain)" = leanprover/lean4:v4.34.0
