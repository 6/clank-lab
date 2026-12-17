"""Generate Lean scalar tests. The association of s,d to views is external."""
from collections import Counter
import json
from pathlib import Path
import check

keys, *pieces = json.loads(Path('dual.json').read_text())
reps = {check.typ(i):i for i in range(4096)}
mat = {t:check.fixed(m,keys) for t,m in reps.items()}


def slack(mask, v):
    counts = Counter(check.typ(i) for i in range(4096) if i & mask == i)
    h = check.lin((n,comp[t]) for t,n in counts.items())
    return check.add(h,check.mul([-check.typ(mask).count((2,2))],check.mul(check.D,v[-2])))


print("import Polynomial\nnamespace Cage.Interval")
for (l,r), v in zip([(0,11),(11,12),(12,132)],pieces,strict=True):
    comp = {t:check.add(*(check.mul(row,p) for row,p in zip(rows, v[:16]+[v[-1]])))
            for t,rows in mat.items()}
    print(f'def piece{l} : Scalars := ⟨{v[0]}, {v[-1]}, {v[-2]}, '
          f'{slack(4094,v)}, {slack(4078,v)}⟩')
    print(f'theorem test{l} : tests {l} {r} piece{l} = true := by decide +kernel')
    print(f'#print axioms test{l}')
print("""open Std Lean.Grind
theorem scalar_tests {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] (x : K) (hx : 0 < x) (hu : x ≤ 1) :
    (Piece x 0 11 ∧ correct x piece0) ∨ (Piece x 11 12 ∧ correct x piece11) ∨
    (Piece x 12 132 ∧ correct x piece12) := by
  rcases cover x hx hu with h|h|h
  · exact .inl ⟨h, sound h piece0 test0⟩
  · exact .inr (.inl ⟨h, sound h piece11 test11⟩)
  · exact .inr (.inr ⟨h, sound h piece12 test12⟩)
#print axioms scalar_tests
end Cage.Interval""")
