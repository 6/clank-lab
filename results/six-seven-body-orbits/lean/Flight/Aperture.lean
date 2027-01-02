import Flight.Joint
import Flight.Alternatives
import Flight.Merged

/-! # Uniform tube sizes in the scattered variables -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Filter Set
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (d : Triple n) (hm : ∀ i, 0 < m i)
    {c C v z b B : ℝ}

def span (n : ℕ) (v z : ℝ) := v^(-SixSeven.a n-z+0.0003)
def aperture (n : ℕ) (v z : ℝ) := v^(-1+eps n-z+0.0006)

structure InTube (n : ℕ) (v z : ℝ) (y P : Space) : Prop where
  pos : 0 < ‖P‖
  cap : ‖P‖ ≤ radius v z
  time : |along y P| ≤ span n v z
  perp : ‖y - along y P • P‖ ≤ aperture n v z

lemma in_tube (hα : α = 1) (hc : 0 < c) (hC : 0 < C) (hb : 0 < b) (hB : 0 < B) :
    ∀ᶠ v in atTop, ∀ q u, Function.Injective q → outgoing hm c C v d (q,u) →
    ∀ z : ℝ, b*v^z ≤ ‖d.p hm u‖ → ‖d.p hm u‖ ≤ B*v^z →
    InTube n v z (d.y hm q) (scatter (d.my hm) (d.y hm q,d.p hm u)) := by
  let K := Real.sqrt (2 * (d.mx hm).μ * (m d.i*m d.j)^2 / c)
  have hk : 0 ≤ K := Real.sqrt_nonneg _
  have hd : 0 ≤ d.upper hm := by unfold Triple.upper; positivity
  filter_upwards [eventual_base, outgoing_cone d hm hα hc hC,up_const (2*B) (by positivity),
    down_const (b/2) (by positivity), up_const (d.upper hm*2) (by positivity),
    up_const C hC.le, up_const (2*K) (by positivity),
    up_const (Setting.d*2) (by positivity)] with v h hcone hu hl hy hC' hk' hd' q u hf ho z h₁ h₂
  have hv := h.pos
  obtain ⟨hw,hs,hp⟩ := hcone (q,u) hf ho
  let P := scatter (d.my hm) (d.y hm q,d.p hm u)
  obtain ⟨hlo,hhi⟩ := scatter_norm hα hw hs hp
  have hlo' : Down v ‖P‖ (-0.0001+z) :=
    (show v^(-0.0001+z) ≤ b/2*v^z from h.dm hl (h.down z)).trans
      (by rw [div_mul_eq_mul_div]; exact (div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 2)).trans hlo)
  have hpos : 0 < ‖P‖ := (Real.rpow_pos_of_pos hv _).trans_le hlo'
  refine ⟨hpos,hhi.trans ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans ?_),?_,?_⟩
  · rw [←mul_assoc]
    exact h.le (h.um hu (h.up z)) (h.down _) (by linarith)
  · apply (along_bound _ hpos).trans
    have hle : ‖d.y hm q‖ ≤ d.upper hm*2*s n v := by
      rw [mul_assoc]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans ((d.xy_le hm q).trans
        (mul_le_mul_of_nonneg_left ho.2.2.2.1 hd))
    exact (div_le_div_of_nonneg_right hle hpos.le).trans
      (h.le (h.ud (h.um hy (h.up _)) hlo') (h.down _) (by linarith))
  · have he := (hard_pair d hm hα hf hv hc ho.2.2.2.2.2.2.2.1).2
    let L := C*lam n v + (2*K)/v
    have hL : Up v L (0.0001+max (0.0001+(-1+eps n)) (0.0001-1)) := by
      unfold L
      rw [lam_eq n hv]
      exact h.plus (h.um hC' (h.up _)) (h.ud hk' h.low)
    have hj (i j : Fin Setting.d) : |minor (d.y hm q) P i j| ≤ 2*L := by
      apply (scatter_minor hα hw hs hp i j).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
      have ha : |minor (d.x q) (d.px hm u) i j + minor (d.y hm q) (d.p hm u) i j| ≤ C*lam n v :=
        ho.2.2.2.2.2.1 i j
      have ht := abs_sub (minor (d.x q) (d.px hm u) i j + minor (d.y hm q) (d.p hm u) i j)
        (minor (d.x q) (d.px hm u) i j)
      rw [add_sub_cancel_left] at ht
      unfold L
      rw [mul_div_assoc]
      change ‖d.x q‖ * ‖d.px hm u‖ ≤ K/v at he
      linarith [minor_bound (d.x q) (d.px hm u) i j]
    have eq : d.y hm q - along (d.y hm q) P • P = ((NBody.split (axis P) (d.y hm q)).2 : Space) :=
      sub_eq_iff_eq_add'.mpr (along_eq _ hpos)
    rw [eq]
    refine (transverse_size hpos (mul_nonneg (by norm_num) hL.1) hj).trans ?_
    rw [←mul_assoc]
    exact h.le (h.ud (h.um hd' hL) hlo') (h.down _) (by unfold eps; split <;> norm_num <;> linarith)

end SixSeven.Flight.Twin
