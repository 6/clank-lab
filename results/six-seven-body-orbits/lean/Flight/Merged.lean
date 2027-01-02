import Flight.Zone

/-! # Merged angular box for a visit with a short outer edge -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Filter
open scoped ENNReal
set_option synthInstance.maxSize 4096
variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : Config (Fin n)} {H C v W U : ℝ}

def windowBox (H W U : ℝ) (z : FullPhase d.Merged) :=
  ‖moment (d.mass hm) z.1‖ ≤ H ∧ ‖moment (d.mass hm) z.2‖ ≤ H ∧
  (∀ a b : Space, ‖a‖ = 1 → ‖b‖ = 1 → |totalSpin (d.mass hm) z.1 z.2 a b| ≤ H) ∧
  ‖z‖ ≤ W ∧ ∃ i j, i ≠ j ∧ ‖z.1 j - z.1 i‖ ≤ U

def WindowLaw : Prop :=
  ∀ H : ℝ, 0 < H → ∃ A : ℝ, 0 ≤ A ∧ ∀ W U : ℝ, 0 < W → 0 < U →
    volume {z | windowBox d hm H W U z} ≤ ENNReal.ofReal (A * W^rows n * U^(n-3))

lemma short_merged (hu : U < 1) (hs : separation d hm q ≤ U) :
    ∃ i j : d.Merged, i ≠ j ∧ ‖d.merged hm q j - d.merged hm q i‖ ≤ U := by
  by_contra! hn
  have aux (e : Fin n × Fin n) : U < testDistance d hm e q := by
    obtain ⟨i,j⟩ := e
    simp only [testDistance]
    split
    · next he =>
      by_cases hi : d.Outside i
      · rw [collapse_outside d hm hi]
        by_cases hj : d.Outside j
        · rw [collapse_outside d hm hj]
          exact hn (some ⟨i,hi⟩) (some ⟨j,hj⟩) (fun h => he.1 (congrArg Subtype.val (Option.some.inj h)))
        rw [collapse_inside d hm hj]
        exact hn (some ⟨i,hi⟩) none (by simp)
      have hj := he.2.resolve_left hi
      rw [collapse_inside d hm hi,collapse_outside d hm hj]
      exact hn none (some ⟨j,hj⟩) (by simp)
    exact hu
  apply hs.not_gt
  erw [separation,Finset.inf'_apply,Finset.lt_inf'_iff]
  exact fun i _ => aux i

def enlarged (H C : ℝ) := H + Setting.d * (Setting.d * C)

lemma merged_window (hv : 1 ≤ v) (hc : 0 ≤ C) (hu : U < 1)
    (hz : Zone d hm H C v (q,u)) (hs : separation d hm q ≤ U)
    (hw : ‖(d.merged hm q,d.merged hm u)‖ ≤ W) :
    windowBox d hm (enlarged H C) W U (d.merged hm q,d.merged hm u) := by
  obtain ⟨he,_,_,_,_,_,_,hj⟩ := hz
  have hb : H ≤ enlarged H C := le_add_of_nonneg_right (by positivity)
  refine ⟨by rw [merged_moment]; exact he.center.trans hb,
    by rw [merged_moment]; exact he.momentum.trans hb,?_,hw,short_merged d hm hu hs⟩
  intro a b ha hb
  refine (d.merged_bound hm hj a b ha hb (he.spin a b ha hb)).trans ?_
  have hl : lam n v ≤ 1 := by
    rw [lam_eq n (zero_lt_one.trans_le hv)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hv (by unfold eps;split <;> norm_num)
  unfold enlarged
  gcongr
  exact mul_le_of_le_one_right hc hl

lemma merged_cap (hz : Zone d hm H C v (q,u)) :
    ‖(d.merged hm q,d.merged hm u)‖ ≤ C*v :=
  max_le (merged_norm d hm hz.2.2.2.2.2.1) (merged_norm d hm hz.2.2.2.2.2.2.1)

lemma merged_cut (hα : α = 1) (hH : 0 ≤ H) (hC : 1 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ v in atTop, ∀ q u, Zone d hm H C v (q,u) →
      ‖(d.merged hm q,d.merged hm u)‖ ≤ L * cut v ‖d.x q‖ := by
  obtain ⟨L,hl,hb⟩ := norm_from_energy d hm hα hH
  have hs : -a n < -gamma n := by unfold a gamma;split <;> norm_num
  refine ⟨max C L,hC.trans (le_max_left _ _),?_⟩
  filter_upwards [eventual_separation hm,eventually_power hs (4*d.upper hm),
    eventually_ge_atTop 1] with v he hr hv q u hz
  have hc := merged_cap d hm hz
  obtain ⟨hc',hf,hcl,hr',hq,_,_,_⟩ := hz
  have hp : 0 < ‖d.x q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne d.hij.symm))
  have hu : 0 ≤ d.upper hm := by unfold Triple.upper; positivity
  have hx : ‖d.x q‖ ≤ qScale n v/2 := by
    change 4*d.upper hm * s n v ≤ qScale n v at hr
    linarith [d.xy_le hm q, norm_nonneg (d.y hm q),mul_le_mul_of_nonneg_left hr' hu]
  have hn := hb q u hc' hp (by linarith [qScale_le_one n hv]) (offpair_of_outer hm hq
    (half_separated d hm he hr' le_rfl) hp hx hcl.1 hcl.2)
  rw [Prod.norm_def,max_le_iff] at hn
  have hh := max_le (merged_norm d hm (outer_of_norm hm d hn.1))
    (merged_norm d hm (outer_of_norm hm d hn.2))
  unfold cut
  rw [mul_min_of_nonneg _ _ (show 0 ≤ max C L by linarith [le_max_left C L])]
  exact le_min (hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    (hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end SixSeven.Flight
