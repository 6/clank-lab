import StripLimit

/-! The polynomial windows fit inside one exponential prefix.
The three gaps in the profile cutoffs are equal. -/
namespace Traffic.V2.Dyadic.Family
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology

namespace Valid
variable {f : Family} {ε : ℝ} (h : f.Valid ε)
include h

theorem room : ∀ᶠ i in atTop, 2*((f.plan i).U:ℝ) ≤ (f.plan i).D * (f.plan i).t := by
  have ht : 0 < f.s.t := by unfold Shape.t; linarith only [h.shape.small]
  have H := Subexp.decay (Subexp.const (2*f.U/f.s.t)) h.growth
  filter_upwards [H.eventually_lt_const zero_lt_one] with i hi
  rw [f.D_eq]
  exact (div_le_iff₀ ht).mp ((div_lt_one (pow_pos f.E_pos i)).mp hi).le

theorem fit : ∀ᶠ i in atTop, (f.plan i).L + 2*(f.plan i).K ≤ (f.plan i).D := by
  have H := Subexp.decay (Subexp.add (Subexp.pow Subexp.index 3)
    (Subexp.scale (Subexp.pow Subexp.index 2) 2)) h.growth
  filter_upwards [H.eventually_lt_const zero_lt_one] with i hi
  have hn : (i:ℝ)^3 + 2*(i:ℝ)^2 ≤ ((f.plan i).D:ℝ) := by
    rw [f.D_eq]
    exact ((div_lt_one (pow_pos f.E_pos i)).mp hi).le
  change i^3 + 2*i^2 ≤ _
  exact_mod_cast hn

theorem buffer : ∀ᶠ i in atTop, 2*((f.plan i).M:ℝ)+2 ≤ (f.plan i).u*(2:ℝ)^(f.plan i).N := by
  have H := h.rounding _ (Subexp.add (Subexp.scale
    (Subexp.scale Subexp.index (f.j:ℝ)) 2) (Subexp.const 2))
  filter_upwards [H.eventually_lt_const h.shape.hd] with i hi
  change 2*((f.j*i:ℕ):ℝ)+2 ≤ _
  push_cast
  exact (div_le_iff₀ (by positivity)).mp hi.le

theorem large : ∀ᶠ i : ℕ in atTop, 100*(f.U:ℝ) ≤ i * f.s.δ := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (100*f.U / f.s.δ))
  filter_upwards [ht] with i hi
  exact (div_le_iff₀ h.shape.hd).mp hi

end Valid

theorem gaps {f : Family} {i : ℕ} (hi : 1 ≤ i) (hu : 100*(f.U:ℝ) ≤ i * f.s.δ) :
    let p := f.plan i
    2*((p.J+5:ℕ):ℝ)*p.U ≤ p.K*(p.lo - p.b) ∧
    (((p.J+5:ℕ):ℝ)+1)*p.U ≤ p.K*(p.mid-p.lo) ∧
    (3*(p.K:ℝ)+1)*p.U ≤ p.L*(p.t-p.mid) := by
  have h₁ : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h₂ := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) f.U) h₁
  have h₃ := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) f.U) (one_le_pow₀ h₁ (n := 2))
  have ha := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg i)
  have hb := mul_le_mul_of_nonneg_left hu (sq_nonneg (i:ℝ))
  simp only [Plan.lo,Plan.mid,Plan.t,Plan.b,plan]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> linarith only [ha,hb,h₂,h₃,Nat.cast_nonneg (α := ℝ) f.U]

end
end Traffic.V2.Dyadic.Family

#print axioms Traffic.V2.Dyadic.Family.Valid.room
#print axioms Traffic.V2.Dyadic.Family.Valid.fit
#print axioms Traffic.V2.Dyadic.Family.Valid.buffer
#print axioms Traffic.V2.Dyadic.Family.gaps
