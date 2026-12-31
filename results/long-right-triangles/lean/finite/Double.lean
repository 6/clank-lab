import Geometry
import Chord


open Filter Complex Topology Graham.Axes
open scoped ComplexConjugate
noncomputable section
namespace Graham.Germs
variable {E : Subfield ℂ}

/-- The new midpoint is a real multiple of the old one. We construct
the first endpoint w for the chord from 1 to r. Thus u = conj w. -/
def ratio (r : ℂ) := Real.sqrt ((1 - ‖r-1‖^2) / ‖1+r‖^2)
def first (r : ℂ) := ratio r * (1+r) - (r-1)

lemma product {r : ℂ} (h : ‖r‖ = 1) : r * conj r = 1 := by
  rw [mul_conj,normSq_eq_norm_sq,h]; norm_num

lemma norm_mem (e : Closed E) {r : ℂ} (hr : r ∈ E) : ((‖r‖^2:ℝ) : ℂ) ∈ E := by
  rw [← normSq_eq_norm_sq,← mul_conj]
  exact E.mul_mem hr (e.star hr)

lemma first_unit (e : Closed E) {r : ℂ} (hr : UnitIn E r) (small : ‖r-1‖ < 1)
    (pos : 0 < ‖1+r‖) : UnitIn E (first r) := by
  constructor
  · refine E.sub_mem (E.mul_mem (e.root ?_) (E.add_mem E.one_mem hr.1)) (E.sub_mem hr.1 E.one_mem)
    rw [ofReal_div,ofReal_sub,ofReal_one]
    exact E.div_mem (E.sub_mem E.one_mem (norm_mem e (E.sub_mem hr.1 E.one_mem)))
      (norm_mem e (E.add_mem E.one_mem hr.1))
  have a : 0 ≤ 1 - ‖r-1‖^2 := by nlinarith [norm_nonneg (r-1)]
  have b : ratio r ^ 2 * ‖1+r‖^2 = 1 - ‖r-1‖^2 := by
    rw [ratio,Real.sq_sqrt (div_nonneg a (sq_nonneg _)),div_mul_cancel₀ _ (by positivity)]
  have c : first r * conj (first r) =
      (ratio r:ℂ)^2 * ((1+r)*conj (1+r)) + (r-1)*conj (r-1) := by
    simp only [first,map_sub,map_add,map_mul,map_one,conj_ofReal]
    linear_combination -2 * (ratio r : ℂ) * product hr.2
  rw [mul_conj,mul_conj,mul_conj,normSq_eq_norm_sq,normSq_eq_norm_sq,normSq_eq_norm_sq] at c
  norm_cast at c
  nlinarith [norm_nonneg (first r)]

lemma first_limit {f : ℕ → ℂ} (l : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun n => first (f n)) atTop (𝓝 1) := by
  have t : ContinuousAt first 1 := by
    unfold first ratio
    fun_prop (disch := norm_num)
  have h : first 1 = 1 := by
    simp [first,ratio,← two_mul]
  exact h ▸ (show Tendsto (fun n => first (f n)) atTop (𝓝 (first 1)) from t.tendsto.comp l)

theorem double (e : Closed E) (r : U E) : ∃ u : U E, ∀ s : U E,
    p (s*r*u) - p (s/u) = (2 : ℕ) • (p (s*r) - p s) := by
  obtain ⟨f,h,l,hf⟩ := r.property
  have a := (l.sub (tendsto_const_nhds (x := (1:ℂ)))).norm.eventually
    (gt_mem_nhds (show ‖(1:ℂ)-1‖ < 1 by simp))
  have b := ((tendsto_const_nhds (x := (1:ℂ))).add l).norm.eventually
    (lt_mem_nhds (show 0 < ‖(1:ℂ)+1‖ by norm_num))
  obtain ⟨w,hw⟩ := liftUnit (fun n => first (f n)) (by
    filter_upwards [h,a,b] with n hn an bn
    exact first_unit e hn an bn) (first_limit l)
  have core : val r - val w * val w = (val r - 1 + (val r - 1)) * val w := by
    change rep f = val r at hf
    rw [hw,← hf]
    apply Germ.coe_eq.mpr
    filter_upwards [h,a,b] with n hn an bn
    have key : f n * conj (first (f n)) - first (f n) = f n - 1 + (f n - 1) := by
      simp only [first,map_mul,map_add,map_sub,map_one,conj_ofReal]
      linear_combination ((ratio (f n) : ℂ) - 1) * product hn.2
    linear_combination first (f n) * key - f n * product (first_unit e hn an bn).2
  refine ⟨w⁻¹,fun s => ?_⟩
  rw [div_inv_eq_mul,two_smul]
  apply Subtype.ext
  change val s * val r * val w⁻¹ - 1 - (val s * val w - 1) =
    val s * val r - 1 - (val s - 1) + (val s * val r - 1 - (val s - 1))
  have inv : val w⁻¹ * val w = 1 := w.val.inv_mul
  apply w.val.mul_left_inj.mp
  change _ * val w = _ * val w
  linear_combination val s * core + val s * val r * inv

/-- Exact incompatibility with separation
for all nonzero displacements, for either Z = ±iH (in fact any Z ≠ 0,1). -/
theorem obstruction (e : Closed E) {z : ℂ} (hz : z ∈ E) (ne : z ≠ 0) (diff : z ≠ 1) :
    ¬ ∀ d : G E, d ≠ 0 → ∃ f g k : G E → ZMod 2,
      (∀ (x : G E) (t : U E), f x + g (x+p t) + k (x+Z hz ne (p t)) = 0) ∧ f 0 ≠ f d :=
  Chord.contradiction (Z hz ne) p (Subtype.ext (sub_self (1 : R))) (generate e)
    (diagonal hz ne diff) third (infinite_order E) (double e)

#print axioms obstruction
end Graham.Germs
