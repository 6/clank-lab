import Flight.Cost

/-! # Torque against the corrected relative velocity

The edge's own monopole cancels. The velocity correction is charged only
through its time integral, even at the initial time. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable [Setting] {X U D A : ℝ → Space} {b C E H M : ℝ}

lemma minor_change {x y e a : Space} {t : ℝ} (i j : Fin Setting.d)
    (hx : HasDerivAt X (y-e) t) (hy : HasDerivAt U (M • grav x + a) t)
    (h₁ : X t = x) (h₂ : U t = y) :
    HasDerivAt (fun r => minor (X r) (U r) i j)
      (minor x a i j - minor e y i j) t := by
  have hd (f : ℝ → Space) (w : Space) (h : HasDerivAt f w t) (k : Fin Setting.d) :
      HasDerivAt (fun s => f s k) (w k) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t h
  refine (((hd X _ hx i).mul (hd U _ hy j)).sub
    ((hd U _ hy i).mul (hd X _ hx j))).congr_deriv ?_
  simp only [minor,h₁,h₂,grav,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  ring

structure Turn (b M : ℝ) (X U D A : ℝ → Space) : Prop where
  position : ∀ t ∈ Icc 0 b, HasDerivAt X (U t - D t) t
  velocity : ∀ t ∈ Icc 0 b, HasDerivAt U (M • grav (X t) + A t) t

namespace Turn

lemma torque (h : Turn b M X U D A) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (hx : ∀ t ∈ Icc 0 b, ‖X t‖ ≤ C) (hu : ∀ t ∈ Icc 0 b, ‖U t‖ ≤ C)
    (ha : Cost b A E) (hd : Cost b D H) (i j : Fin Setting.d) :
    |minor (X b) (U b) i j - minor (X 0) (U 0) i j| ≤ 2*C*E + 2*C*H := by
  have h₁ := ha.mul (u := fun t => minor (X t) (A t) i j)
    (show 0 ≤ 2*C by positivity) (by
      intro t ht
      rw [Real.norm_eq_abs,mul_assoc]
      exact (minor_bound _ _ _ _).trans (by have := hx t ht; gcongr))
  have h₂ := hd.mul (u := fun t => minor (D t) (U t) i j)
    (show 0 ≤ 2*C by positivity) (by
      intro t ht
      rw [Real.norm_eq_abs,mul_assoc,mul_comm C]
      exact (minor_bound _ _ _ _).trans (by have := hu t ht; gcongr))
  rw [← Real.norm_eq_abs]
  exact (h₁.sub h₂ hb).change hb fun t ht =>
    minor_change i j (h.position t ht) (h.velocity t ht) rfl rfl

lemma impulse (h : Turn b M X U D A) (hb : 0 ≤ b) (ha : Cost b A E)
    (hg : Cost b (fun t => grav (X t)) H) :
    ‖U b - U 0‖ ≤ |M| * H + E :=
  ((hg.smul M).add ha hb).change hb h.velocity

end Turn

lemma grav_cost (hα : α = 1) (hx : ContinuousOn X (Icc 0 b))
    (hp : ∀ t ∈ Icc 0 b, 0 < ‖X t‖)
    (h : (∫ t in (0:ℝ)..b, 1/‖X t‖^2) ≤ E) :
    Cost b (fun t => grav (X t)) E := by
  refine ⟨_,continuousOn_const.div (hx.norm.pow 2)
    (fun t ht => pow_ne_zero _ (hp t ht).ne'),?_,h⟩
  intro t ht
  change _ ≤ 1/‖X t‖^2
  rw [grav_norm,hα,one_mul,one_add_one_eq_two,Real.rpow_neg (norm_nonneg _),Real.rpow_two,one_div]

lemma grav_shift_cost (hα : α = 1) (hc : 0 ≤ C) (he : 0 ≤ E)
    (hg : Cost b (fun t => grav (X t)) H)
    (hp : ∀ t ∈ Icc 0 b, 1 ≤ C*‖X t‖)
    (hd : ∀ t ∈ Icc 0 b, ‖D t - X t‖ ≤ E) (hs : 2*C*E ≤ 1) :
    Cost b (fun t => grav (D t) - grav (X t)) (320*C*E*H) := by
  refine hg.mul (by positivity) fun t ht => ?_
  have h := hp t ht
  have hx : 0 < ‖X t‖ := pos_of_mul_pos_right (zero_lt_one.trans_le h) hc
  have hc' : 0 < C := pos_of_mul_pos_left (zero_lt_one.trans_le h) hx.le
  have hsmall : ‖D t-X t‖ ≤ ‖X t‖/2 := by
    apply (hd t ht).trans
    apply le_of_mul_le_mul_left _ hc'
    linarith
  have hv := grav_variation (norm_pos_iff.mp hx) hsmall
  rw [add_sub_cancel,hα,show (1:ℝ)+2 = 3 by norm_num,Real.rpow_neg hx.le,Real.rpow_ofNat] at hv
  rw [grav_norm,hα,one_mul,one_add_one_eq_two,Real.rpow_neg hx.le,Real.rpow_two]
  refine hv.trans ?_
  field_simp
  nlinarith [hd t ht,mul_le_mul_of_nonneg_left h he]

end SixSeven.Flight
