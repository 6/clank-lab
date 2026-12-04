#!/bin/sh
set -eu
script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "${1:-$script_dir/../lean}"

lean_version=$(lean --version)
printf '%s\n' "$lean_version" | grep -F 'commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b,'
lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real \
  Mathlib.Basic.ENNReal.Basic Mathlib.Data.List.OfFn Mathlib.Data.List.Sublists \
  Mathlib.Algebra.Polynomial.Taylor Mathlib.Algebra.Polynomial.Degree.SmallDegree \
  Mathlib.Algebra.Polynomial.Roots Mathlib.NumberTheory.Divisors \
  Mathlib.NumberTheory.ArithmeticFunction.Misc \
  Mathlib.Analysis.SpecialFunctions.Pow.NNReal Mathlib.NumberTheory.BernoulliPolynomials \
  Mathlib.RingTheory.Localization.Integral \
  Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Data.Fintype.Order
mathlib_rev=$(git -C .lake/packages/mathlib rev-parse HEAD)
if [ "$mathlib_rev" != 5ed2965256430c3649e86755f9576b54eca72435 ]; then
  printf 'Unexpected Mathlib revision %s\n' "$mathlib_rev" >&2
  exit 1
fi

lake build Audit
# Re-elaborate the guards even when Lake reuses the compiled Audit module.
lake env lean Audit.lean
