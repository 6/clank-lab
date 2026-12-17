import Dimension
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory Metric
namespace LineCase
universe u

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {f : X → ℝ}

theorem defaultProfile (lip : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (c : X) (s A : ℝ) (hs : 0 < s) (ha : 0 < A) (hf : μ (ball c s) ≠ ⊤)
    (hm : s / (2*A) ≤ μ.real (ball c s)) :
    ∃ p : X → ℝ, (∀ x, |p x| ≤ 1) ∧ (∀ x, f x ≤ f c - s → p x = 0) ∧
      (∀ x, f c + s ≤ f x → p x = 1) ∧
      ∀ x y, s * |p x - p y| ≤ (2*A) * μ.real (ball c s ∩ f ⁻¹' Set.uIcc (f x) (f y)) := by
  let B := ball c s
  let U (t : ℝ) := B ∩ f ⁻¹' Set.Iic t
  let m := μ.real B
  have hmpos : 0 < m := (div_pos hs (by positivity : 0 < 2*A)).trans_le hm
  have hsm : s ≤ (2*A)*m := by
    have h := (div_le_iff₀ (by positivity : 0 < 2*A)).1 hm
    simpa [mul_comm] using h
  have subB (t : ℝ) : U t ⊆ B := Set.inter_subset_left
  have finU (t : ℝ) : μ (U t) ≠ ⊤ := measure_ne_top_of_subset (subB t) hf
  have monoU {a b : ℝ} (h : a ≤ b) : U a ⊆ U b := by
    intro z hz
    exact ⟨hz.1, hz.2.trans h⟩
  have hfmeas : Measurable f := by
    have hL : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul (by simpa using lip)
    exact hL.continuous.measurable
  have measU (t : ℝ) : MeasurableSet (U t) :=
    isOpen_ball.measurableSet.inter (hfmeas isClosed_Iic.measurableSet)
  have proj (z : X) (hz : z ∈ B) : f c - s < f z ∧ f z < f c + s := by
    have hd := (lip z c).trans_lt (mem_ball.mp hz)
    rw [Real.dist_eq, abs_lt] at hd
    constructor <;> linarith [hd.1, hd.2]
  let p : X → ℝ := fun x => μ.real (U (f x)) / m
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro x
    have h := measureReal_mono (subB (f x)) hf
    rw [show p x = μ.real (U (f x)) / m by rfl,
      abs_of_nonneg (div_nonneg measureReal_nonneg hmpos.le)]
    exact (div_le_iff₀ hmpos).2 (by simpa using h)
  · intro x hx
    have hU : U (f x) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact (not_lt_of_ge ((hz.2 : f z ≤ f x).trans hx)) (proj z hz.1).1
    simp [p, hU]
  · intro x hx
    have hU : U (f x) = B := by
      apply Set.Subset.antisymm (subB (f x))
      intro z hz
      exact ⟨hz, (proj z hz).2.le.trans hx⟩
    simp [p, hU, m, hmpos.ne']
  · have ordered (x y : X) (hxy : f x ≤ f y) :
        s * |p x - p y| ≤ (2*A) * μ.real (B ∩ f ⁻¹' Set.uIcc (f x) (f y)) := by
      let H := B ∩ f ⁻¹' Set.uIcc (f x) (f y)
      have hfin : μ H ≠ ⊤ := measure_ne_top_of_subset Set.inter_subset_left hf
      have hsub : U (f y) \ U (f x) ⊆ H := by
        intro z hz
        refine ⟨hz.1.1, ?_⟩
        rw [Set.mem_preimage, Set.uIcc_of_le hxy]
        exact ⟨le_of_lt (lt_of_not_ge fun h => hz.2 ⟨hz.1.1, h⟩), hz.1.2⟩
      have hdiff := measureReal_mono hsub hfin
      rw [measureReal_sdiff (monoU hxy) (measU _) (finU _)] at hdiff
      have hmono := measureReal_mono (monoU hxy) (finU (f y))
      have hp : p x ≤ p y := (div_le_div_iff_of_pos_right hmpos).2 hmono
      have hpm : |p x - p y| * m ≤ μ.real H := by
        rw [abs_of_nonpos (sub_nonpos.mpr hp), neg_sub]
        change (μ.real (U (f y)) / m - μ.real (U (f x)) / m) * m ≤ μ.real H
        rw [← sub_div, div_mul_cancel₀ _ hmpos.ne']
        exact hdiff
      calc
        s * |p x - p y| ≤ ((2*A)*m) * |p x - p y| :=
          mul_le_mul_of_nonneg_right hsm (abs_nonneg _)
        _ = (2*A) * (|p x - p y| * m) := by ring
        _ ≤ (2*A) * μ.real H := mul_le_mul_of_nonneg_left hpm (by positivity)
    intro x y
    rcases le_total (f x) (f y) with h | h
    · exact ordered x y h
    · simpa only [abs_sub_comm (p y) (p x), Set.uIcc_comm (f y) (f x)] using ordered y x h

omit [MetricSpace X] [BorelSpace X] in
theorem slabMass {W : ℝ} (hw : 0 < W) (hm : CoverMass μ f 1 W) (x y : X) :
    μ (f ⁻¹' Set.uIcc (f x) (f y)) ≤ ENNReal.ofReal (W * dist (f x) (f y)) := by
  have sub (r : ℝ) (hr : dist (f x) (f y) ≤ r) :
      f ⁻¹' Set.uIcc (f x) (f y) ⊆ f ⁻¹' closedBall (f x) r := by
    intro z hz
    simp only [Set.mem_preimage, mem_closedBall, Real.dist_eq, abs_le] at hz ⊢ hr
    rcases le_total (f x) (f y) with h | h
    · rw [Set.uIcc_of_le h] at hz
      constructor <;> linarith [hz.1, hz.2]
    · rw [Set.uIcc_comm, Set.uIcc_of_le h] at hz
      constructor <;> linarith [hz.1, hz.2]
  by_cases hd : 0 < dist (f x) (f y)
  · exact (measure_mono (sub _ le_rfl)).trans (by simpa using hm (f x) _ hd)
  · have hzero : dist (f x) (f y) = 0 := le_antisymm (le_of_not_gt hd) dist_nonneg
    let T := f ⁻¹' Set.uIcc (f x) (f y)
    have hbound (r : ℝ) (hr : 0 < r) : μ T ≤ ENNReal.ofReal (W*r) :=
      (measure_mono (sub r (by simpa [hzero] using hr.le))).trans (by simpa using hm (f x) r hr)
    have hfin : μ T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 zero_lt_one)
    have hreal (r : ℝ) (hr : 0 < r) : (μ T).toReal ≤ W*r := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound r hr)
      simpa [ENNReal.toReal_ofReal (mul_nonneg hw.le hr.le)] using hh
    have h0 : (μ T).toReal = 0 := by
      by_contra hn
      have hpos : 0 < (μ T).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn)
      have hh := hreal ((μ T).toReal / (2*W)) (div_pos hpos (by positivity))
      have he : W * ((μ T).toReal / (2*W)) = (μ T).toReal / 2 := by
        field_simp
      linarith
    rw [← ENNReal.ofReal_toReal hfin, h0, hzero, mul_zero]

omit [MeasurableSpace X] [BorelSpace X] in
theorem normalize (hf : Regular f) :
    ∃ g : X → ℝ, Regular g ∧ (∀ x y, dist (g x) (g y) ≤ dist x y) ∧ (∀ x y, dist (g x) (g y) ≤ dist (f x) (f y)) := by
  obtain ⟨C, M, hC, lip, cov⟩ := hf
  have hc : 0 < C := by linarith
  let g : X → ℝ := fun x => f x / C
  have glip (x y : X) : dist (g x) (g y) ≤ dist x y := by
    have h := lip x y
    rw [Real.dist_eq] at h
    simp only [g, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc]
    exact (div_le_iff₀ hc).2 (by simpa [mul_comm] using h)
  refine ⟨g, ⟨C*C, M, ?_, ?_, ?_⟩, glip, ?_⟩
  · nlinarith
  · intro x y
    exact (glip x y).trans (by
      have hcc : 1 ≤ C*C := by nlinarith
      simpa using mul_le_mul_of_nonneg_right hcc (dist_nonneg (x := x) (y := y)))
  · intro t r hr
    obtain ⟨S, hS, cover⟩ := cov (C*t) (C*r) (mul_pos hc hr)
    refine ⟨S, hS, fun x hx => ?_⟩
    simp only [g, Real.dist_eq] at hx
    have hb : dist (f x) (C*t) < C*r := by
      rw [Real.dist_eq]
      have he : f x - C*t = C * (f x / C - t) := by field_simp
      rw [he, abs_mul, abs_of_pos hc]
      exact mul_lt_mul_of_pos_left hx hc
    obtain ⟨z, hz, hzx⟩ := cover x hb
    exact ⟨z, hz, by simpa [mul_assoc] using hzx⟩

  · intro x y
    simp only [g, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc]
    exact div_le_self (abs_nonneg _) hC
end LineCase
