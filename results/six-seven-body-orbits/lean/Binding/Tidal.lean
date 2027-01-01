import Common.Basic
import NBody.BinaryStop

/-! Appendix B, the unaveraged correction F on the band. We differentiate
in physical time and normalize energy by v². All momenta in the work
estimate are expressed through relative velocities. -/
noncomputable section
namespace SixSeven.Binding
open NBody Set
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
  {i j : Fin n} {D v : ℝ}

def exterior (i j : Fin n) (q : Config (Fin n)) (k : Others i j) : Space :=
  q k - (massesAt hm i j).center (q i) (q j)

def weights (m : Fin n → ℝ) (i j : Fin n) (k : Others i j) : ℝ := m k

def F (i j : Fin n) (v : ℝ) (q u : Config (Fin n)) : ℝ :=
  (binding hm q u i j +
    (massesAt hm i j).bias (weights m i j) (q j - q i) (exterior hm i j q)) / v^2

def tidalCost (i j : Fin n) (v D : ℝ) (u : Config (Fin n)) : ℝ :=
  2304 * (massesAt hm i j).total * (massesAt hm i j).hardRadius^2 /
    (v^5 * D^4) * ∑ k : Others i j, m k * (‖exterior hm i j u k‖ / v)

lemma hard_length (hα : α = 1) (hv : 0 < v)
    {q u : Config (Fin n)} (he : binding hm q u i j ≤ -(v^2/2)) :
    ‖q j - q i‖ ≤ (massesAt hm i j).hardRadius / v^2 := by
  have hh := (massesAt hm i j).hard_bound hv he
  simpa [len, hα, Real.rpow_neg hv.le, div_eq_mul_inv] using hh

lemma error_F (hα : α = 1) (hv : 0 < v) (hD : 0 < D)
    (hd : (massesAt hm i j).hardRadius / v^2 ≤ D/2)
    {q u : Config (Fin n)} (he : binding hm q u i j ≤ -(v^2/2))
    (hy : ∀ k, D ≤ ‖exterior hm i j q k‖) :
    |F hm i j v q u - binding hm q u i j / v^2| ≤
      (∑ k : Others i j, m k) * (massesAt hm i j).total *
        320 * (massesAt hm i j).hardRadius^2 / (v^2 * D)^3 := by
  let p := massesAt hm i j
  have hx := hard_length hm hα hv he
  have hb := p.bias_bound (weights m i j) (fun k => (hm k).le) hD (hx.trans hd) hy
  have hp := p.total_pos
  rw [hα, show (1:ℝ)+2 = ↑(3:ℕ) by norm_num, Real.rpow_neg hD.le, Real.rpow_natCast] at hb
  rw [F, ← sub_div, add_sub_cancel_left, abs_div, abs_of_pos (sq_pos_of_pos hv)]
  refine (div_le_div_of_nonneg_right hb (sq_nonneg v)).trans ?_
  change _ ≤ (∑ k : Others i j, m k) * p.total * 320 * p.hardRadius^2 / (v^2 * D)^3
  calc
    _ ≤ (∑ k, weights m i j k) * (p.total *
        (320 * (D^3)⁻¹ * (p.hardRadius / v^2)^2)) / v^2 := by
      have hw : 0 ≤ ∑ k, weights m i j k := Finset.sum_nonneg fun k _ => (hm k).le
      gcongr
    _ = _ := by unfold weights; field_simp

lemma work_bound (hα : α = 1) (hv : 0 < v) (hD : 0 < D)
    {q : Config (Fin n)} (hy : ∀ k, D ≤ ‖exterior hm i j q k‖) (u : Config (Fin n)) :
    work (weights m i j) (exterior hm i j q) (exterior hm i j u) ≤
      (v / D^4) * ∑ k : Others i j, m k * (‖exterior hm i j u k‖ / v) := by
  rw [work, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := Real.rpow_le_rpow_of_nonpos hD (hy k) (show -(α+3) ≤ 0 by rw [hα]; norm_num)
  rw [hα, show (1:ℝ)+3 = ↑(4:ℕ) by norm_num, Real.rpow_neg hD.le, Real.rpow_natCast] at h
  rw [hα, show (1:ℝ)+3 = ↑(4:ℕ) by norm_num]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    (show 0 ≤ weights m i j k from (hm k).le)).trans_eq ?_
  unfold weights
  field_simp

lemma deriv_F (hα : α = 1) (hv : 0 < v) (hD : 0 < D) (hij : i ≠ j)
    (hd : (massesAt hm i j).hardRadius / v^2 ≤ D/2)
    {q u : ℝ → Config (Fin n)} {I : Set ℝ} (hr : Regular m q u I) {t : ℝ} (ht : t ∈ I)
    (he : binding hm (q t) (u t) i j ≤ -(v^2/2))
    (hy : ∀ k, D ≤ ‖exterior hm i j (q t) k‖) :
    ∃ f, HasDerivAt (fun τ => F hm i j v (q τ) (u τ)) f t ∧
      |f| ≤ tidalCost hm i j v D (u t) := by
  let p := massesAt hm i j
  let w := weights m i j
  let x := fun τ => q τ j - q τ i
  let z := fun τ => u τ j - u τ i
  let y := fun τ => exterior hm i j (q τ)
  let b := exterior hm i j (u t)
  have hq := hasDerivAt_pi.mp (hr.position t ht)
  have hu := hasDerivAt_pi.mp (hr.velocity t ht)
  have hx : HasDerivAt x (z t) t := (hq j).sub (hq i)
  have hz : HasDerivAt z (p.acceleration (x t) (p.externalForce w (x t) (y t))) t := by
    refine ((hu j).sub (hu i)).congr_deriv ?_
    rw [force_second hij, force_first hij]
    exact p.relative_acceleration w _ _ (fun k : Others i j => q t k)
  have hy' (k) : HasDerivAt (fun τ => y τ k) (b k) t :=
    (hq k).sub (p.center_deriv (hq i) (hq j))
  have hn : x t ≠ 0 := sub_ne_zero.mpr ((hr.free t ht).ne hij.symm)
  have hn' (k) : y t k ≠ 0 := norm_pos_iff.mp (hD.trans_le (hy k))
  have hh := hard_length hm hα hv he
  have hxy (k) : ‖x t‖ ≤ ‖y t k‖/2 :=
    (hh.trans hd).trans (div_le_div_of_nonneg_right (hy k) (by norm_num))
  refine ⟨_, (p.corrected_deriv w hx hz hy' hn hn' hxy).div_const (v^2), ?_⟩
  have hg := p.transfer_bound w (fun k => (hm k).le) b hh hn' hxy
  have hp := p.total_pos
  rw [abs_div, abs_of_pos (sq_pos_of_pos hv)]
  refine (div_le_div_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left
    (work_bound hm hα hv hD hy (u t)) (by positivity))) (sq_nonneg v)).trans_eq ?_
  unfold tidalCost
  dsimp only [p]
  field_simp

end SixSeven.Binding
