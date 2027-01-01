import Main.Endpoint
import Main.Increase

noncomputable section
namespace SixSeven
open NBody Binding Filter Set

lemma one_sided_energy {A B e f X Y R v : ℝ} (_hv : 0 < v) (hx : 0 ≤ X)
    (hin : |A - e - X| ≤ R) (hout : |B - f - Y| ≤ R) :
    e/v^2 - f/v^2 ≤ |B/v^2 - A/v^2| + (2*R + Y)/v^2 := by
  have h₁ : e - f ≤ A - B + (2*R + Y) := by
    linarith [(abs_le.mp hin).1,(abs_le.mp hout).2]
  have h₂ := div_le_div_of_nonneg_right h₁ (sq_nonneg v)
  rw [sub_div,add_div,sub_div] at h₂
  exact h₂.trans (add_le_add (by rw [abs_sub_comm]; exact le_abs_self _) le_rfl)

variable {n : ℕ} [Setting] {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

def exitCost (v c : ℝ) (w : Triple n) (u : Config (Fin n)) : ℝ :=
  (2*((∑ l, m l)^2 / (c*s n v)) + ‖w.p hm u‖^2 / (2*(w.my hm).μ))/v^2

def deltaH (v : ℝ) (q u : ℝ → Config (Fin n)) (b : Visit n) : ℝ :=
  |b.triple.Hstar hm (q b.exit) (u b.exit) / v^2 -
    b.triple.Hstar hm (q b.entry) (u b.entry) / v^2|

def gain (G : ℝ → ℝ) (v : ℝ) (q u : ℝ → Config (Fin n)) (b : Visit n) : ℝ :=
  count hm G v (q b.exit) (u b.exit) - count hm G v (q b.entry) (u b.entry)

/-- A positive increase selects an exit pair. The incoming kinetic
term has been dropped with its favorable sign. -/
theorem visit_gain (hα : α = 1) {v c C L : ℝ} (hc : 0 < c) (hv : SlabScale hm v c)
    {G : ℝ → ℝ} (hG : Cutoff G) (hL : 0 ≤ L)
    (hlip : ∀ x y, |G x - G y| ≤ L * |x-y|)
    {q u : ℝ → Config (Fin n)} {b : Visit n} (hb : VisitBounds hm v C q u b)
    (hpos : 0 < gain hm G v q u b) :
    ∃ w, b.triple.Same w ∧ w.Closest (q b.exit) ∧
      w.e hm (q b.exit) (u b.exit) < -0.6*v^2 ∧
      gain hm G v q u b ≤ L * (deltaH hm v q u b + exitCost hm v c w (u b.exit)) := by
  obtain ⟨τ,⟨ha,hd⟩,_⟩ := hb.deep
  have he := (ha.trans hd).le
  have hs := s_pos n hv.positive
  obtain ⟨t,_,_,hin,h₁⟩ := endpoint_state hm hα hc hv hG (u b.entry) b.triple
    (hb.separated b.entry (left_mem_Icc.mpr he)) (by rw [hb.enters]; exact ⟨by linarith, le_rfl⟩)
  obtain ⟨w,hw,hq,hout,h₂⟩ := endpoint_state hm hα hc hv hG (u b.exit) b.triple
    (hb.separated b.exit (right_mem_Icc.mpr he)) (by rw [hb.leaves]; exact ⟨by linarith, le_rfl⟩)
  unfold gain at hpos ⊢
  rw [hin,hout] at hpos
  refine ⟨w,hw,hq,?_,?_⟩
  · apply (div_lt_iff₀ (sq_pos_of_pos hv.positive)).mp
    exact hG.contribution (lt_of_le_of_lt (hG.nonneg _) (sub_pos.mp hpos))
  · rw [hin,hout]
    have hwpos := (w.my hm).μ_pos
    have htpos := (t.my hm).μ_pos
    have hv' := hv.positive
    exact hG.growth hL hlip (by unfold deltaH exitCost; positivity)
      (one_sided_energy hv' (by positivity) h₁ h₂)

end SixSeven
