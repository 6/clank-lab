import Challenge

namespace Challenge
open Separation Finset
open scoped Classical
noncomputable section

def goodAt (M : Machine) (o : Oracle) (b : ℕ) :=
  0 < b ∧ (∃ x, o b = graph x 1) ∧
  (mass (fun c => (M.run b c).success o) / Fintype.card (Fin (M.coins b+1))) *
    size b ≤ (2:ℚ) * ↑(M.p b + 2*M.t b + M.d b + 1)

theorem recurring (M : ℕ → Machine) (o : Oracle)
    (h : ∀ i, ∃ b ≥ i, goodAt (M i) o b)
    (N : Machine) (hn : ∀ r, ∃ i ≥ r, M i = N) :
    ∀ r, ∃ b ≥ r, goodAt N o b := by
  intro r
  obtain ⟨i,hi,rfl⟩ := hn r
  obtain ⟨b,hb,hg⟩ := h i
  exact ⟨b,hi.trans hb,hg⟩

theorem recurring_advice (E : ∀ k, Batch.Layout k)
    (M : ∀ _ : ℕ, ∀ b, Batch.Program b) (o : Oracle)
    (h : ∀ i, ∃ b ≥ i, 0 < b ∧ b % 2 = 0 ∧ (M i b).bad (E b) o)
    (P : ∀ b, Batch.Program b) (hp : ∀ r, ∃ i ≥ r, ∀ b, M i b = P b) :
    ∀ r, ∃ b ≥ r, 0 < b ∧ b % 2 = 0 ∧ (P b).bad (E b) o ∧
    (2*((P b).p+2*(P b).t+(P b).d+1) ≤ size b → ∀ a : (P b).D, ∃ j : (P b).I,
      (P b).rate (E b) o a j * size b ≤
      8 * ↑((P b).p+2*(P b).t+(P b).d+1) * ((P b).h+1:ℚ)) := by
  intro r
  obtain ⟨i,hi,he⟩ := hp r
  obtain ⟨b,hb,hb',even,hg⟩ := h i
  rw [he b] at hg
  exact ⟨b,hi.trans hb,hb',even,hg,fun hq => advice_input (E b) (P b) hg hq⟩

/-- Finite form of sharpness. The ratio to the upper bound is between
1 - (q+1)/(n+1) - 1/(n+1) and 1, for n ≥ 1. -/
lemma power_bounds (u : ℚ) (hu : 0 ≤ u) (hu' : u ≤ 1) (d : ℕ) :
    d*u - d*(d-1)*u^2/2 ≤ 1-(1-u)^d ∧ 1-(1-u)^d ≤ d*u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ (1-u),Nat.cast_succ]
    constructor
    · nlinarith [ih.1,mul_le_mul_of_nonneg_left ih.2 hu]
    · nlinarith [mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hu')]

theorem ratio (n q : ℕ) (hn : 1 ≤ n) :
    let R := (1-(((n:ℚ)-1)/(n+1))^(q+1))*n/(2*(q+1))
    1-((q:ℚ)+2)/(n+1) ≤ R ∧ R ≤ 1 := by
  have h : (1:ℚ) ≤ n := by exact_mod_cast hn
  have hu : (2:ℚ)/(n+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hf := power_bounds _ (by positivity) hu (q+1)
  rw [show (1:ℚ)-2/(n+1) = (n-1)/(n+1) by field_simp; ring,Nat.cast_succ] at hf
  dsimp
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf.1 (Nat.cast_nonneg n)) (by positivity))
    field_simp
    nlinarith
  · refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf.2 (Nat.cast_nonneg n)) (by positivity)) ?_
    field_simp
    linarith

#print axioms recurring
#print axioms recurring_advice
#print axioms ratio
theorem sharp_limit (q : ℕ → ℕ)
    (hq : ∀ δ : ℚ, 0 < δ → ∃ l, ∀ b ≥ l, (q b : ℚ) ≤ δ * size b) :
    ∀ ε : ℚ, 0 < ε → ∃ l, ∀ b ≥ l,
      let n : ℚ := size b
      let R := (1-((n-1)/(n+1))^(q b+1))*n/(2*(q b+1))
      1-ε < R ∧ R ≤ 1 := by
  intro ε he
  obtain ⟨l,hl⟩ := hq (ε/2) (by positivity)
  have hd := ε.den_pos
  refine ⟨max l (4*ε.den),fun b hb => ?_⟩
  have hh := hl b (le_trans (le_max_left _ _) hb)
  have hg : 4*ε.den ≤ size b :=
    le_trans (le_max_right _ _) (le_trans hb (size_large b))
  have hn : 1 ≤ size b := by omega
  have hf : (1:ℚ) ≤ ε * ε.den := by
    have ht : ε * (ε.den:ℚ) = ε.num :=
      (eq_div_iff (by positivity)).mp (Rat.num_div_den ε).symm
    rw [ht]
    exact_mod_cast (show (1:ℤ) ≤ ε.num from Rat.num_pos.mpr he)
  have hm : (4:ℚ) * ε.den ≤ size b := by exact_mod_cast hg
  obtain ⟨h₁,h₂⟩ := ratio _ (q b) hn
  refine ⟨lt_of_lt_of_le ?_ h₁,h₂⟩
  apply sub_lt_sub_left
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hm he.le]

#print axioms sharp_limit
end
end Challenge
