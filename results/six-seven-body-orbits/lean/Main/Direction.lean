import Common.Transfer
import Common.Relabel

noncomputable section
namespace SixSeven.Triple
open NBody
open scoped RealInnerProductSpace
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
local notation "d" => Setting.d

lemma moment_entry (t : Triple n) (q u : Config (Fin n)) (i j : Fin d) :
    m t.i*q t.i i*u t.i j + m t.j*q t.j i*u t.j j + m t.k*q t.k i*u t.k j =
    (m t.i + m t.j + m t.k)*t.cm hm q i*t.cm hm u j +
      t.x q i*t.px hm u j + t.y hm q i*t.p hm u j := by
  have h := pair_bilinear (t.mx hm) (q t.i i) (q t.j i) (u t.i j) (u t.j j)
  have g := pair_bilinear (t.my hm) (t.g hm q i) (q t.k i) (t.g hm u j) (u t.k j)
  change m t.i*_ * _ + m t.j*_ * _ =
    (t.mx hm).total*t.g hm q i*t.g hm u j + t.x q i*t.px hm u j at h
  change (t.mx hm).total*t.g hm q i*t.g hm u j + m t.k*q t.k i*u t.k j =
    (m t.i + m t.j + m t.k)*t.cm hm q i*t.cm hm u j + t.y hm q i*t.p hm u j at g
  linarith only [h,g]

variable {t w : Triple n}
lemma Same.spin_eq (h : t.Same w) (q u : Config (Fin n)) :
    t.spin hm q u = w.spin hm q u := by
  have he (i j : Fin d) := t.moment_entry hm q u i j
  have hf (i j : Fin d) :
      t.x q i*t.px hm u j + t.y hm q i*t.p hm u j =
      w.x q i*w.px hm u j + w.y hm q i*w.p hm u j := by
    specialize he i j
    rw [h.sum (fun l => m l*q l i*u l j),h.sum m,h.cm_eq hm,h.cm_eq hm,
      w.moment_entry hm] at he
    linarith only [he]
  funext i j
  unfold spin
  linarith only [hf i j,hf j i]

lemma Same.outer (h : t.Same w) {q : Config (Fin n)} {R : ℝ}
    (hq : t.OuterBound hm q R) : w.OuterBound hm q R :=
  ⟨by rw [← h.cm_eq hm]; exact hq.1,fun l hl => hq.2 _ ((h l).mpr hl)⟩

lemma radial_ne {q u : Config (Fin n)} {B : ℝ} (hs : ∀ i j, |w.spin hm q u i j| ≤ B)
    (h : (d:ℝ)*(d*B) + 3*(‖w.x q‖ * ‖w.px hm u‖) < ‖w.y hm q‖ * ‖w.p hm u‖) :
    ⟪w.x q,w.px hm u⟫ + ⟪w.y hm q,w.p hm u⟫ ≠ 0 := by
  let Y := w.y hm q
  let P := w.p hm u
  let X := w.x q
  let A := w.px hm u
  have hb : 0 ≤ (d:ℝ)*(d*B) := by
    by_cases hd : Nonempty (Fin d)
    · obtain ⟨i⟩ := hd
      have := (abs_nonneg _).trans (hs i i)
      positivity
    · simp [show d = 0 by simpa using hd]
  change (d:ℝ)*(d*B) + 3*(‖X‖ * ‖A‖) < ‖Y‖*‖P‖ at h
  have hp : 0 < ‖Y‖*‖P‖ := lt_of_le_of_lt (by positivity) h
  have hy := pos_of_mul_pos_left hp (norm_nonneg _)
  have hz := pos_of_mul_pos_right hp (norm_nonneg _)
  let E := ‖Y‖⁻¹ • Y
  let F := ‖P‖⁻¹ • P
  have he : ‖E‖ = 1 := by unfold E; rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hy.ne']
  have hf : ‖F‖ = 1 := by unfold F; rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hz.ne']
  have ha (x : Space) (e : Space) (he' : ‖e‖ = 1) : |⟪x,e⟫| ≤ ‖x‖ := by
    simpa [he'] using abs_real_inner_le_norm x e
  have hw : |wedge X A E F| ≤ 2*(‖X‖*‖A‖) := by
    rw [wedge,two_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (ha _ _ he) (ha _ _ hf) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (ha _ _ hf) (ha _ _ he) (abs_nonneg _) (norm_nonneg _))
  have hi := form_bound hs E F he hf
  rw [w.spin_form hm] at hi
  change |wedge X A E F + wedge Y P E F| ≤ _ at hi
  have hj : wedge Y P E F * (‖Y‖*‖P‖) = (‖Y‖*‖P‖)^2 - ⟪Y,P⟫^2 := by
    unfold wedge E F
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      real_inner_comm P Y]
    field_simp
  intro hn
  change ⟪X,A⟫ + ⟪Y,P⟫ = 0 at hn
  have ht : |⟪Y,P⟫| ≤ ‖X‖*‖A‖ := by
    rw [show ⟪Y,P⟫ = -⟪X,A⟫ by linarith, abs_neg]
    exact abs_real_inner_le_norm _ _
  have hu : wedge Y P E F + |⟪Y,P⟫| < ‖Y‖*‖P‖ := by
    linarith only [h,(abs_le.mp hi).2,(abs_le.mp hw).1,ht]
  have hv := mul_lt_mul_of_pos_right hu hp
  have hk := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm Y P) (abs_nonneg ⟪Y,P⟫)
  rw [← sq,sq_abs] at hk
  linarith only [hj,hv,hk]

end SixSeven.Triple
