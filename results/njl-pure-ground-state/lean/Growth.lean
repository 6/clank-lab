import Dynamics

/-! Iterated commutators with a finite-range Hamiltonian. Each site meets
at most `deg` bonds, and a commutator with one bond adds at most one site.
This is the counting bound in the proof of Lemma 8. -/
namespace NJL.Growth
open Filter Topology NJL.Dynamics
noncomputable section
variable {A V B : Type} [CStarAlgebra A] [DecidableEq V]

/-- Finite systems indexed by n. `Loc s X` says X is supported on s. -/
structure Bonds (A V B : Type) [CStarAlgebra A] [DecidableEq V] where
  Loc : Finset V → A → Prop
  H : ℕ → selfAdjoint A
  bonds : ℕ → Finset B
  h : ℕ → B → A
  ends : ℕ → B → V × V
  J : ℝ
  deg : ℕ
  sum : ∀ n, (H n : A) = ∑ b ∈ bonds n, h n b
  bound : ∀ n, ∀ b ∈ bonds n, ‖h n b‖ ≤ J
  degree : ∀ n x, ((bonds n).filter fun b => (ends n b).1 = x ∨ (ends n b).2 = x).card ≤ deg
  far : ∀ n b s X, Loc s X → (ends n b).1 ∉ s → (ends n b).2 ∉ s → Commute (h n b) X
  grow : ∀ n b s X, Loc s X → Loc (insert (ends n b).1 (insert (ends n b).2 s)) (ad (h n b) X)
  stable : ∀ s X, Loc s X → ∃ t Y, Loc t Y ∧ ∀ᶠ n in atTop, ad (H n : A) X = Y

namespace Bonds
variable (D : Bonds A V B)

/-- The bonds of system n that meet s. -/
def meets (n : ℕ) (s : Finset V) : Finset B :=
  (D.bonds n).filter fun b => (D.ends n b).1 ∈ s ∨ (D.ends n b).2 ∈ s

theorem meets_card (n : ℕ) (s : Finset V) : (D.meets n s).card ≤ s.card * D.deg := by
  classical
  have sub : D.meets n s ⊆ s.biUnion fun x =>
      (D.bonds n).filter fun b => (D.ends n b).1 = x ∨ (D.ends n b).2 = x := by
    intro b hb
    obtain ⟨hb, h⟩ := Finset.mem_filter.mp hb
    rcases h with h | h
    · exact Finset.mem_biUnion.mpr ⟨_, h, Finset.mem_filter.mpr ⟨hb, Or.inl rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨_, h, Finset.mem_filter.mpr ⟨hb, Or.inr rfl⟩⟩
  exact (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun x _ => D.degree n x)

theorem ad_sum (n : ℕ) {s : Finset V} {X : A} (hX : D.Loc s X) :
    ad (D.H n : A) X = ∑ b ∈ D.meets n s, ad (D.h n b) X := by
  have all : ad (D.H n : A) X = ∑ b ∈ D.bonds n, ad (D.h n b) X := by
    simp only [ad_apply, D.sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [all, meets]
  refine (Finset.sum_filter_of_ne fun b _ hb => ?_).symm
  by_contra bad
  obtain ⟨h1, h2⟩ := not_or.mp bad
  exact hb (by rw [ad_apply, (D.far n b s X hX h1 h2).eq, sub_self])

theorem ad_norm {H X : A} {J : ℝ} (h : ‖H‖ ≤ J) : ‖ad H X‖ ≤ 2 * J * ‖X‖ := by
  rw [ad_apply]
  have h1 := (norm_mul_le H X).trans (mul_le_mul_of_nonneg_right h (norm_nonneg X))
  have h2 := (norm_mul_le X H).trans (mul_le_mul_of_nonneg_left h (norm_nonneg X))
  linarith [norm_sub_le (H * X) (X * H)]

theorem card_grow {b : B} {n : ℕ} {s : Finset V}
    (h : (D.ends n b).1 ∈ s ∨ (D.ends n b).2 ∈ s) :
    (insert (D.ends n b).1 (insert (D.ends n b).2 s)).card ≤ s.card + 1 := by
  rcases h with h | h
  · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)]
    exact Finset.card_insert_le _ _
  · rw [Finset.insert_eq_of_mem h]
    exact Finset.card_insert_le _ _

/-- The k-fold commutator, with the rising factorial c(c+1)...(c+k-1). -/
theorem iterate (n k : ℕ) (hJ : 0 ≤ D.J) : ∀ (s : Finset V) (X : A) (c : ℕ), D.Loc s X →
    s.card ≤ c → ‖(ad (D.H n : A) ^ k) X‖ ≤
      ‖X‖ * (2 * D.J * D.deg) ^ k * (c.ascFactorial k : ℝ) := by
  induction k with
  | zero => intro s X c _ _; simp
  | succ k ih =>
    intro s X c hX hc
    have e : (ad (D.H n : A) ^ (k+1)) X = (ad (D.H n : A) ^ k) (ad (D.H n : A) X) := by
      rw [pow_succ]; rfl
    have asc : (c : ℝ) * ((c+1).ascFactorial k : ℝ) = (c.ascFactorial (k+1) : ℝ) := by
      exact_mod_cast (Nat.succ_ascFactorial c k).trans Nat.ascFactorial_succ.symm
    have one : ∀ b ∈ D.meets n s, ‖(ad (D.H n : A) ^ k) (ad (D.h n b) X)‖ ≤
        2 * D.J * ‖X‖ * (2 * D.J * D.deg) ^ k * ((c+1).ascFactorial k : ℝ) := by
      intro b hb
      obtain ⟨hb, hs⟩ := Finset.mem_filter.mp hb
      refine (ih _ _ (c+1) (D.grow n b s X hX) ((D.card_grow hs).trans (by omega))).trans ?_
      have := ad_norm (X := X) (D.bound n b hb)
      have := D.deg.cast_nonneg (α := ℝ)
      gcongr
    rw [e, D.ad_sum n hX, map_sum]
    refine (norm_sum_le_of_le _ one).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← asc]
    have hm : ((D.meets n s).card : ℝ) ≤ c * D.deg := by
      exact_mod_cast (D.meets_card n s).trans (Nat.mul_le_mul_right _ hc)
    calc ((D.meets n s).card : ℝ) *
          (2 * D.J * ‖X‖ * (2 * D.J * D.deg) ^ k * ((c+1).ascFactorial k : ℝ))
        ≤ (c * D.deg) * (2 * D.J * ‖X‖ * (2 * D.J * D.deg) ^ k * ((c+1).ascFactorial k : ℝ)) := by
          gcongr
      _ = ‖X‖ * (2 * D.J * D.deg) ^ (k+1) * (c * ((c+1).ascFactorial k : ℝ)) := by ring

theorem ascFactorial_bound (c k : ℕ) : c.ascFactorial k ≤ 2 ^ c * k.factorial * 2 ^ k := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose']
  have h : (c + k - 1).choose k ≤ 2 ^ (c + k) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc k.factorial * (c + k - 1).choose k ≤ k.factorial * 2 ^ (c + k) := Nat.mul_le_mul_left _ h
    _ = 2 ^ c * k.factorial * 2 ^ k := by rw [pow_add]; ring

theorem settles (k : ℕ) : ∀ (s : Finset V) (X : A), D.Loc s X →
    ∃ t Y, D.Loc t Y ∧ ∀ᶠ n in atTop, (ad (D.H n : A) ^ k) X = Y := by
  induction k with
  | zero => exact fun s X hX => ⟨s, X, hX, Eventually.of_forall fun n => by simp⟩
  | succ k ih =>
    intro s X hX
    obtain ⟨t, Y, hY, h⟩ := D.stable s X hX
    obtain ⟨u, Z, hZ, h'⟩ := ih t Y hY
    refine ⟨u, Z, hZ, (h.and h').mono fun n hn => ?_⟩
    rw [pow_succ]
    change (ad (D.H n : A) ^ k) (ad (D.H n : A) X) = Z
    rw [hn.1, hn.2]

/-- The hypothesis of `exists_dynamics`, with a radius independent of X. -/
theorem controlled (hJ : 0 ≤ D.J) {s : Finset V} {X : A} (hX : D.Loc s X) :
    Controlled D.H (4 * D.J * D.deg) X := by
  refine ⟨‖X‖ * 2 ^ s.card, fun k => ⟨fun n => ?_, ?_⟩⟩
  · refine (D.iterate n k hJ s X s.card hX le_rfl).trans ?_
    have h : (s.card.ascFactorial k : ℝ) ≤ 2 ^ s.card * k.factorial * 2 ^ k := by
      exact_mod_cast ascFactorial_bound s.card k
    calc ‖X‖ * (2 * D.J * D.deg) ^ k * (s.card.ascFactorial k : ℝ)
        ≤ ‖X‖ * (2 * D.J * D.deg) ^ k * (2 ^ s.card * k.factorial * 2 ^ k) := by gcongr
      _ = ‖X‖ * 2 ^ s.card * k.factorial * (4 * D.J * D.deg) ^ k := by
          rw [show 4 * D.J * D.deg = 2 * D.J * D.deg * 2 by ring, mul_pow _ (2:ℝ)]; ring
  · obtain ⟨_, Y, _, h⟩ := D.settles k s X hX
    exact ⟨Y, h⟩

#print axioms controlled
end Bonds
end
end NJL.Growth
