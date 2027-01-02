import Flight.PhaseShell
import Flight.Spread
import Common.PairShell

/-! # Pointwise bounds on the closest chart at small radius -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped RealInnerProductSpace

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : Config (Fin n)} {H R B r Q : ℝ}

def momentumCap (H : ℝ) :=
  Real.sqrt ((H + (∑ i, m i)^2/2 + m d.i*m d.j) * (2*((d.mx hm).μ+(d.my hm).μ)))

omit [Setting] in
lemma cap_nonneg (H : ℝ) : 0 ≤ momentumCap d hm H := Real.sqrt_nonneg _

lemma shell_of_closest (hα : α = 1) (hH : 0 ≤ H)
    (hq : Function.Injective q) (hc : d.Closest q) (hs : d.Qge hm q Q)
    (hx : ∀ i, ¬d.Outside i → ‖q i-d.cm hm q‖ ≤ Q/2)
    (hR : d.OuterBound hm q R) (hu : d.OuterBound hm u R)
    (he : |totalEnergy m q u| ≤ H)
    (hr : d.upper hm * d.S hm q ≤ r) (hr₁ : r ≤ 1) (hr₂ : r ≤ Q/2) :
    ShellState d hm R H (momentumCap d hm H) r (q,u) := by
  have hp : 0 < ‖d.x q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq.ne d.hij.symm))
  have hr' := (d.xy_le hm q).trans hr
  have hb : ‖d.x q‖ ≤ r := by linarith [norm_nonneg (d.y hm q)]
  have ht : ‖d.y hm q‖ ≤ r := by linarith [norm_nonneg (d.x q)]
  have h := (binding_bounds d hm hα hp
    (offpair_of_outer hm hs hx hp (hb.trans hr₂) hc.1 hc.2) hu he).2
  rw [binding_eq d hm hα] at h
  let M := H + (∑ i, m i)^2/2 + m d.i*m d.j
  have hM : 0 ≤ M := add_nonneg (by positivity) (mul_pos (hm _) (hm _)).le
  have hh : ‖d.px hm u‖^2 / (2*(d.mx hm).μ) + ‖d.p hm u‖^2 / (2*(d.my hm).μ)
      ≤ M / ‖d.x q‖ := by
    have h₁ : H ≤ H / ‖d.x q‖ := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hH (hb.trans hr₁))
    unfold M
    rw [add_div,add_div,div_div]
    linarith
  have ha := (d.mx hm).μ_pos
  have hc' := (d.my hm).μ_pos
  have aux (p : Space) (μ : ℝ) (hμ : 0 < μ) (hμ' : μ ≤ (d.mx hm).μ+(d.my hm).μ)
      (hi : ‖p‖^2/(2*μ) ≤ M/‖d.x q‖) :
      ‖p‖ ≤ momentumCap d hm H * ‖d.x q‖ ^ (-(1/2:ℝ)) := by
    apply square_to_radius (mul_nonneg hM (by positivity))
    rw [mul_div_right_comm]
    exact ((div_le_iff₀ (by positivity)).mp hi).trans (mul_le_mul_of_nonneg_left
      (by gcongr) (div_nonneg hM hp.le))
  exact ⟨hR,hu,he,hp,hb,ht,aux _ _ hc' (by linarith)
    ((le_add_of_nonneg_left (by positivity)).trans hh),aux _ _ ha (by linarith)
    ((le_add_of_nonneg_right (by positivity)).trans hh)⟩

lemma radial_bound (hp : 0 < d.S hm q) (hs : ShellState d hm R H B r (q,u)) :
    |radial d hm q u / d.S hm q| ≤ d.upper hm * B * ‖d.x q‖ ^ (-(1/2:ℝ)) := by
  have hb : 0 ≤ B * ‖d.x q‖ ^ (-(1/2:ℝ)) := (norm_nonneg _).trans hs.p
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hs.px (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hs.p (norm_nonneg _)))).trans ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right (d.xy_le hm q) hb).trans_eq (by ring)

lemma measurable_shell (R H B r : ℝ) :
    MeasurableSet {z | ShellState d hm R H B r z} := by
  have ho (f : FullPhase (Fin n) → Config (Fin n)) (hf : Measurable f) :
      MeasurableSet {z | d.OuterBound hm (f z) R} := by
    unfold Triple.OuterBound Triple.cm Triple.g PairMass.center
    rw [ofPred_and]
    refine MeasurableSet.inter (measurableSet_le ?_ measurable_const) ?_
    · fun_prop
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const
  rw [show {z | ShellState d hm R H B r z} =
      {z : FullPhase (Fin n) | d.OuterBound hm z.1 R ∧ d.OuterBound hm z.2 R ∧
      |totalEnergy m z.1 z.2| ≤ H ∧ 0 < ‖d.x z.1‖ ∧ ‖d.x z.1‖ ≤ r ∧ ‖d.y hm z.1‖ ≤ r ∧
      ‖d.p hm z.2‖ ≤ B * ‖d.x z.1‖ ^ (-(1/2:ℝ)) ∧
      ‖d.px hm z.2‖ ≤ B * ‖d.x z.1‖ ^ (-(1/2:ℝ))} by
        ext z
        exact ⟨fun h => ⟨h.position,h.speed,h.energy,h.positive,h.binary,h.third,h.p,h.px⟩,
          fun ⟨a,b,c,e,f,g,i,j⟩ => ⟨a,b,c,e,f,g,i,j⟩⟩]
  simp only [ofPred_and]
  apply (ho _ measurable_fst).inter
  apply (ho _ measurable_snd).inter
  apply (measurableSet_le (continuous_abs.measurable.comp (Matching.measurable_totalEnergy m)) measurable_const).inter
  unfold Triple.p Triple.px Triple.y Triple.g Triple.x PairMass.center
  repeat' first | apply MeasurableSet.inter | apply measurableSet_le | apply measurableSet_lt
  all_goals fun_prop

end SixSeven.Flight
