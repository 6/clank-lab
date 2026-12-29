import Et0l.Geometry.Families.Compare

/-!
# Proposition B.1

The only hypothesis is `DoublingInput`, which states this published theorem.

E. Breuillard, B. Green and T. Tao, *The structure of approximate groups*, Publ. Math. IHÉS 116
(2012), Theorem 11.1, page 190 (page 66 of arXiv:1110.5008), there credited to E. Hrushovski:

> Let G be a finitely generated group and let K ⩾ 1. Suppose G = ⋃_{n⩾1} A_n, where A_n is an
> increasing union of finite subsets of G such that |A_n²| ⩽ K|A_n| for all n ⩾ 1. Then G is
> virtually nilpotent.

In `DoublingInput` the sets are numbered from `0` and `G` is a type in the lowest universe.
Only the case of the steps `S ∪ {1}` uses the theorem.

The proof is that of Appendix B of the paper. In the choice of the words, the letter number `q`
of one infinite word depends on the largest `l` such that `mu l` divides `q + 1`, and on `q`
modulo `mu (l + 2)`, where `mu (i + 1) = scale i + 1`. The letters are independent. The words
listed at `scale j` have new letters where `mu j` divides `q + 1` and agree with the infinite
word elsewhere. So there are polynomially many factors of each size, a long factor has many
letters that occur in it only once, and one union bound suffices for all scales.

| Step | File |
|---|---|
| Word length, growth of balls (the cited theorem is used here) | `Ball` |
| Decay of the norm under random steps | `Walk` |
| The estimate for random steps in both cases | `Steps` |
| Choice of all letters at once | `Choice` |
| Scales, places of letters, count of factors | `Codes` |
| The letters for all scales | `Construct` |
| Products of terms and (F3) | `Products` |
| The new family | `NewFamily` |
| Comparison with the earlier families | `Compare` |
-/

namespace Et0l.Families

/-- Proposition B.1 of the paper, from Theorem 11.1 of Breuillard, Green and Tao. -/
theorem propositionB1 (hrushovski : DoublingInput) : StepStatement ∧ FiniteStatement :=
  ⟨stepStatement hrushovski, finiteStatement⟩

/-- The statement asked for in `Et0l/Geometry/Families.lean`. -/
theorem goal : Goal := propositionB1

end Et0l.Families

/-- info: 'Et0l.Families.goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.Families.goal
