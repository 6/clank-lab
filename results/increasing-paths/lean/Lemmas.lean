import IncreasingPaths

/-!
The two lemmas of the paper.

The complete bipartite graph has the vertices `Bool × X k`, where `X k` has `2 ^ k` elements
(`IncPaths.card_X`) and the first coordinate is the side. `Bip v w` says that `v` and `w` lie on
different sides. `t v w` is the label of the edge `vw`. A path from `v` is given by the list `l` of
its later vertices, and `(v :: l).Nodup` says that it repeats no vertex. `Inc Bip t 0 v l` says that
each step is an edge and that the labels never decrease. `paths t v r` is the set of all such lists
of length `r`.
-/

namespace Lemmas
open IncPaths

/-- **Lemma 2.** There is a random labeling of the edges of `K_{m,m}`, `m = 2 ^ k`, with labels
smaller than `m` for which the expected number of nondecreasing paths of length `r` from `v` is at most
`C(m, r) exp (-psi k r)`. It is uniform on a finite nonempty set `Ω`, and both sides are multiplied by
the size of `Ω`. -/
theorem expected_paths_le (k : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (t : Ω → Bool × X k → Bool × X k → ℕ),
      (∀ ω v w, t ω v w < 2 ^ k) ∧ (∀ ω v w, t ω v w = t ω w v) ∧
      ∀ v r, (∑ ω, ((paths (t ω) v r).card : ℝ)) ≤
        Fintype.card Ω * ((2 ^ k).choose r *
          Real.exp (-((k + 1) * (r : ℝ) ^ 2 / (8 * 2 ^ k) - (5 / 8 - 1 / (2 * 2 ^ k)) * r))) :=
  inputs.family k

/-- **Lemma 3.** For `k ≥ 3` and `m = 2 ^ k` the edges of `K_{m,m}` have a labeling with labels smaller
than `m` for which every nondecreasing path has length at most `16 m log k / k`. -/
theorem bipartite_labeling (k : ℕ) (hk : 3 ≤ k) :
    ∃ t : Bool × X k → Bool × X k → ℕ, (∀ v w, t v w < 2 ^ k) ∧ (∀ v w, t v w = t w v) ∧
      ∀ v l, (v :: l).Nodup → Inc Bip t 0 v l →
        (l.length : ℝ) ≤ 16 * 2 ^ k * Real.log k / k := by
  obtain ⟨t, h1, h2, h3⟩ := bip_gg k
  refine ⟨t, h1, h2, fun v l hl hi => ?_⟩
  have h := h3 v l hl hi
  rw [gg, ite_eq_left hk] at h
  refine (Nat.cast_le.2 h).trans ((Nat.floor_le (mul_nonneg (by norm_num) (hh_nonneg k))).trans_eq ?_)
  rw [hh]; ring

end Lemmas

/-- info: 'Lemmas.expected_paths_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lemmas.expected_paths_le

/-- info: 'Lemmas.bipartite_labeling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lemmas.bipartite_labeling
