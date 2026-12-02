# Negative controls for the algebraic length theorem.
# Generate three deliberately incorrect variants of the formal proof.
# Usage: python3 lean_mutants.py GaussianBridge.lean OUTDIR ; then compile each OUTDIR/*.lean
# with `lake env lean` in the pinned mathlib checkout. Each must exit nonzero.
import sys, os
src = open(sys.argv[1]).read(); out = sys.argv[2]; os.makedirs(out, exist_ok=True)
muts = {
  # claim the minimum component count equals the minimum slice count (off by one)
  'MutOffByOne': ("IsLeast {k | Admits k C T} (s + 1) :=\n  minimum_component_count hC hT",
                  "IsLeast {k | Admits k C T} s :=\n  minimum_component_count hC hT"),
  # make the centering condition vacuous: the lower bound must break
  'MutNoCenter': ("  centered : ∑ i, w i • l i = 0\n", "  centered : True\n"),
  # use 2lA instead of the Gaussian 3lA in the third moment
  'MutThirdCoeff': ("def thirdFactor (l A : P) : P := l ^ 2 + (3 : K) • A",
                    "def thirdFactor (l A : P) : P := l ^ 2 + (2 : K) • A"),
}
for name, (old, new) in muts.items():
    assert src.count(old) == 1, name
    open(os.path.join(out, name + '.lean'), 'w').write(src.replace(old, new))
print('wrote', ', '.join(sorted(muts)))
