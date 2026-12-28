import Offsets
import Tails
import MarkedKeys

/-! Interior offset collisions at one mesh index. Only the partner is
restricted to the interior. Clipping may create large endpoint masses. -/

namespace Traffic.V2.Collision
noncomputable section
open Finset Offsets Schedule
open scoped Classical

variable {ν γ δ κ : ℝ} {clip : ℕ}

/-- A closed window of width `2 * N * ν` contains at most `2 * N + 1`
lattice points, including both possible ties. -/
theorem window_card (hν : 0 < ν) (s : Finset ℕ) (t b : ℝ) (N : ℕ)
    (hw : ∀ k ∈ s, |t - (point ν clip k + b)| ≤ N * ν) :
    s.card ≤ 2 * N + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let l := s.min' hs
  have hl := (abs_le.mp (hw l (s.min'_mem hs))).2
  have sub : s ⊆ Icc l (l + 2 * N) := by
    intro k hk
    refine mem_Icc.mpr ⟨s.min'_le k hk, ?_⟩
    have hk' := (abs_le.mp (hw k hk)).1
    have h : (k : ℝ) ≤ l + 2 * (N : ℝ) := by
      apply le_of_mul_le_mul_right _ hν
      unfold point at hl hk'
      linarith only [hl, hk']
    exact_mod_cast h
  refine (card_le_card sub).trans ?_
  rw [Nat.card_Icc]
  omega

/-- A cap only on the individual interior atoms is enough. -/
def InteriorCap (P : Law ℕ) (clip : ℕ) (γ ν : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → k < 2 * clip → P.μ k ≤ γ * ν

theorem law_cap (clip : ℕ) (hδ : 0 < δ) (hκ : 0 < κ) (hν : 0 < ν) :
    InteriorCap (law clip hδ hκ hν) clip (1 / δ ^ 2) ν := by
  intro k hk hk'
  exact mass_le (m := -δ / 4) (by positivity) hκ hν hk hk'

variable {P : Law ℕ}

theorem window (hν : 0 < ν) (hγ : 0 ≤ γ) (cap : InteriorCap P clip γ ν)
    (t b : ℝ) (N : ℕ) :
    P.chance (fun k => 0 < k ∧ k < 2 * clip ∧ |t - (point ν clip k + b)| ≤ N * ν)
      ≤ (2 * (N : ℝ) + 1) * γ * ν := by
  let p (k : ℕ) := 0 < k ∧ k < 2 * clip ∧ |t - (point ν clip k + b)| ≤ N * ν
  let s := P.S.filter p
  have hc : (s.card : ℝ) ≤ 2 * (N : ℝ) + 1 := by
    exact_mod_cast window_card (clip := clip) hν s t b N
      (fun _ hk => (mem_filter.mp hk).2.2.2)
  calc
    P.chance p = ∑ k ∈ s, P.μ k := by
      unfold Law.chance Law.avg s
      rw [sum_filter]
      apply sum_congr rfl
      intro k _
      simp only [Law.flag, mul_ite, mul_one, mul_zero]
      split <;> rfl
    _ ≤ ∑ _k ∈ s, γ * ν := sum_le_sum fun k hk => by
      obtain ⟨_, h₁, h₂, _⟩ := mem_filter.mp hk
      exact cap k h₁ h₂
    _ = (s.card : ℝ) * (γ * ν) := by simp
    _ ≤ (2 * (N : ℝ) + 1) * γ * ν := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg hγ hν.le)

/-- Resample just the partner, leaving the anchor and its shift fixed. -/
theorem pair {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hν : 0 < ν) (hγ : 0 ≤ γ) (cap : InteriorCap P clip γ ν)
    (hij : i ≠ j) (a b : ℝ) (N : ℕ) :
    (P.iid ι).chance (fun x => 0 < x j ∧ x j < 2 * clip ∧
      |point ν clip (x i) + a - (point ν clip (x j) + b)| ≤ N * ν)
      ≤ (2 * (N : ℝ) + 1) * γ * ν := by
  unfold Law.chance
  rw [P.refresh j, ← (P.iid ι).const ((2 * (N : ℝ) + 1) * γ * ν)]
  apply Law.mono
  intro x _
  simp only [Function.update_self, Function.update_of_ne hij]
  exact window hν hγ cap (point ν clip (x i) + a) b N

theorem offsets_pair {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι}
    (clip : ℕ) (hδ : 0 < δ) (hκ : 0 < κ) (hν : 0 < ν)
    (hij : i ≠ j) (a b : ℝ) (N : ℕ) :
    ((law clip hδ hκ hν).iid ι).chance (fun x => 0 < x j ∧ x j < 2 * clip ∧
      |point ν clip (x i) + a - (point ν clip (x j) + b)| ≤ N * ν)
      ≤ (2 * (N : ℝ) + 1) * (1 / δ ^ 2) * ν :=
  pair hν (by positivity) (law_cap clip hδ hκ hν) hij a b N

variable {g : Grid} (C : Config g ℕ)

private def shift (j : ℕ) (c : Keys.Label g.m) : ℝ :=
  Band.roundedLog C.ν (c.2 * C.τ) + (j * C.ν) * c.1.val

private theorem key_eq (hX : C.X = point C.ν clip) (x : Fin g.m → ℕ)
    (j : ℕ) (c : Keys.Label g.m) :
    keyTime C x j c = point C.ν clip (x c.1) + shift C j c := by
  simp only [keyTime, y, hX, shift, add_assoc]

/-- Union over the fixed rectangle of labels before testing admission.
The anchor need not itself be admitted, or have an interior offset. -/
theorem partners (hν : 0 < C.ν) (hγ : 0 ≤ γ) (cap : InteriorCap P clip γ C.ν)
    (hX : C.X = point C.ν clip) (a : Keys.Label g.m) (j N : ℕ) :
    (P.iid (Fin g.m)).chance (fun x => ∃ c ∈ E C x, c.1 ≠ a.1 ∧
      0 < x c.1 ∧ x c.1 < 2 * clip ∧
      |keyTime C x j a - keyTime C x j c| ≤ N * C.ν)
      ≤ (g.m : ℝ) * C.L * ((2 * (N : ℝ) + 1) * γ * C.ν) := by
  let Q := P.iid (Fin g.m)
  let labels : Finset (Keys.Label g.m) := univ ×ˢ Icc 1 C.L
  let s := labels.filter (fun c => c.1 ≠ a.1)
  let p (c : Keys.Label g.m) (x : Fin g.m → ℕ) :=
    0 < x c.1 ∧ x c.1 < 2 * clip ∧ |keyTime C x j a - keyTime C x j c| ≤ N * C.ν
  let B := (2 * (N : ℝ) + 1) * γ * C.ν
  have bound (c : Keys.Label g.m) (hc : c ∈ s) : Q.chance (p c) ≤ B := by
    have hca : c.1 ≠ a.1 := (mem_filter.mp hc).2
    simp only [p, key_eq C hX]
    exact pair hν hγ cap (Ne.symm hca) (shift C j a) (shift C j c) N
  have hc : (s.card : ℝ) ≤ (g.m : ℝ) * C.L := by
    have h : s.card ≤ g.m * C.L := by
      calc
        s.card ≤ labels.card := card_filter_le _ _
        _ = g.m * C.L := by simp [labels, Nat.card_Icc]
    exact_mod_cast h
  calc
    _ ≤ Q.chance (fun x => ∃ c ∈ s, p c x) := by
      apply Q.sub
      rintro x _ ⟨c, hE, hca, hp⟩
      obtain ⟨⟨_, hlo, hhi⟩, _⟩ := (memE C x c).mp hE
      exact ⟨c, mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,
        mem_Icc.mpr ⟨by omega, hhi⟩⟩, hca⟩, hp⟩
    _ ≤ ∑ c ∈ s, Q.chance (p c) := Q.union s p
    _ ≤ ∑ _c ∈ s, B := sum_le_sum bound
    _ = (s.card : ℝ) * B := by simp
    _ ≤ (g.m : ℝ) * C.L * B := mul_le_mul_of_nonneg_right hc (by unfold B; positivity)

theorem offsets_partners (clip : ℕ) (hδ : 0 < δ) (hκ : 0 < κ) (hν : 0 < C.ν)
    (hX : C.X = point C.ν clip) (a : Keys.Label g.m) (j N : ℕ) :
    ((law clip hδ hκ hν).iid (Fin g.m)).chance (fun x => ∃ c ∈ E C x, c.1 ≠ a.1 ∧
      0 < x c.1 ∧ x c.1 < 2 * clip ∧
      |keyTime C x j a - keyTime C x j c| ≤ N * C.ν)
      ≤ (g.m : ℝ) * C.L * ((2 * (N : ℝ) + 1) * (1 / δ ^ 2) * C.ν) :=
  partners C hν (by positivity) (law_cap clip hδ hκ hν) hX a j N

end
end Traffic.V2.Collision

#print axioms Traffic.V2.Collision.pair
#print axioms Traffic.V2.Collision.offsets_pair
#print axioms Traffic.V2.Collision.partners
#print axioms Traffic.V2.Collision.offsets_partners
