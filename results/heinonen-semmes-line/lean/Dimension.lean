import Reduction

/- Projected mass and the dimension obstruction. -/
open MeasureTheory Metric Filter Topology
namespace LineCase
universe u

variable {X : Type u} [MetricSpace X] [MeasurableSpace X]
variable {μ : Measure X} {q : ℝ} {f : X → ℝ}

def CoverMass (μ : Measure X) (f : X → ℝ) (q W : ℝ) : Prop :=
  ∀ (t r : ℝ), 0 < r → μ (f ⁻¹' closedBall t r) ≤ ENNReal.ofReal (W * r^q)

omit [MetricSpace X] in
private theorem split (t r w : ℝ) (hw : 0 ≤ w)
    (h : ∀ s, μ (f ⁻¹' closedBall s (r/2)) ≤ ENNReal.ofReal w) :
    μ (f ⁻¹' closedBall t r) ≤ ENNReal.ofReal (w+w) := by
  have sub : f ⁻¹' closedBall t r ⊆ f ⁻¹' closedBall (t-r/2) (r/2) ∪
      f ⁻¹' closedBall (t+r/2) (r/2) := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_union, mem_closedBall,
      Real.dist_eq, abs_le] at hx ⊢
    rcases le_total (f x) t with hl | hg
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  rw [ENNReal.ofReal_add hw hw]
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add (h _) (h _)))

private theorem half_cost {W r : ℝ} (hr : 0 < r) (hq : 1 ≤ q) (hw : 0 ≤ W) :
    W * (r/2)^q + W * (r/2)^q ≤ W * r^q := by
  have hx : (2 : ℝ) ≤ 2^q := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hq
  rw [Real.div_rpow hr.le (by norm_num), ← mul_div_assoc, ← add_div,
    div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ W * r^q by positivity)]

/-- Dividing a closed interval into halves avoids using an upper growth
    estimate at or beyond the ambient diameter. -/
theorem projected (hq : 1 ≤ q) (hg : Growth μ q) (hf : Regular f)
    (a b : X) (hab : a ≠ b) : ∃ W : ℝ, 0 < W ∧ CoverMass μ f q W := by
  obtain ⟨A,hA,g⟩ := hg
  obtain ⟨C,M,hC,_,cov⟩ := hf
  have hA' : 0 < A := by linarith
  have hC' : 0 < C := by linarith
  let W : ℝ := (M+1:ℝ) * (A * (C * 2)^q)
  have hw : 0 < W := by unfold W; positivity
  refine ⟨W,hw,?_⟩
  have aux (n : ℕ) (t r : ℝ) (hr : 0 < r) (hs : C * (2*r) < dist a b * 2^n) :
      μ (f ⁻¹' closedBall t r) ≤ ENNReal.ofReal (W * r^q) := by
    induction n generalizing t r with
    | zero =>
      simp only [pow_zero, mul_one] at hs
      obtain ⟨S,hS,cover⟩ := cov t (2*r) (by positivity)
      have hsub : f ⁻¹' closedBall t r ⊆ ⋃ z ∈ S, ball z (C * (2*r)) := by
        intro x hx
        have hd : dist (f x) t ≤ r := hx
        obtain ⟨z,hz,hxz⟩ := cover x (by linarith)
        exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz,hxz⟩⟩
      apply (measure_mono hsub).trans
      apply (measure_biUnion_finset_le S _).trans
      let cost := A * (C * (2*r))^q
      have hc : 0 ≤ cost := by unfold cost; positivity
      apply le_trans (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal cost)
        (fun z _ => (g z _ (by positivity) ⟨a,b,hs⟩).2))
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hc)]
      apply ENNReal.ofReal_le_ofReal
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.card:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hS.trans (Nat.le_succ M)
      apply (mul_le_mul_of_nonneg_right hcard hc).trans_eq
      unfold cost W
      rw [← mul_assoc C, Real.mul_rpow (by positivity : 0 ≤ C * 2) hr.le]
      ring
    | succ n ih =>
      rw [pow_succ] at hs
      have step := split (μ := μ) (f := f) t r _ (by positivity : 0 ≤ W*(r/2)^q)
        (fun s => ih s _ (by positivity) (by linarith))
      exact step.trans (ENNReal.ofReal_le_ofReal (half_cost hr hq hw.le))
  intro t r hr
  have hd := dist_pos.mpr hab
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C*(2*r)/dist a b) (by norm_num : (1:ℝ)<2)
  exact aux n t r hr (by rw [mul_comm (dist a b)]; exact (div_lt_iff₀ hd).mp hn)


theorem dimension (hq : 1 < q) (hg : Growth μ q) (hf : Regular f) : Subsingleton X := by
  constructor
  intro a b
  by_contra hab
  obtain ⟨W,hw,hW⟩ := projected hq.le hg hf a b hab
  let ρ := (2:ℝ)/2^q
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr1 : ρ < 1 := by
    unfold ρ
    rw [div_lt_iff₀ (by positivity), one_mul]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hq
  have shrink (n : ℕ) : CoverMass μ f q (W * ρ^n) := by
    induction n with
    | zero => simpa using hW
    | succ n ih =>
      intro t r h
      apply (split (μ := μ) (f := f) t r (W * ρ^n * (r/2)^q) (by positivity)
        (fun s => ih s _ (by positivity))).trans
      apply le_of_eq
      congr 1
      rw [pow_succ, Real.div_rpow h.le (by norm_num)]
      unfold ρ
      ring
  obtain ⟨A,hA,g⟩ := hg
  obtain ⟨C,_,hC,lip,_⟩ := hf
  let s := dist a b / 2
  have hd := dist_pos.mpr hab
  have hs : 0 < s := by unfold s; positivity
  have hc : 0 < C := by linarith
  have ha : 0 < A := by linarith
  have hsub : ball a s ⊆ f ⁻¹' closedBall (f a) (C*s) := by
    intro y hy
    exact (lip y a).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le hc.le)
  have low := (g a s hs ⟨a,b, by unfold s; linarith⟩).1.trans (measure_mono hsub)
  have hb (n : ℕ) : s^q/A ≤ W*ρ^n * (C*s)^q :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (low.trans (shrink n (f a) (C*s) (by positivity)))
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul W).mul_const
    ((C*s)^q)
  have := ge_of_tendsto lim (Eventually.of_forall hb)
  simp only [mul_zero, zero_mul] at this
  exact (show 0 < s^q/A by positivity).not_ge this

end LineCase
