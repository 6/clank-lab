import Flight.Reference

/-! # Global existence for the outgoing reference using two equal auxiliary masses -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter
open scoped RealInnerProductSpace

variable [Setting]

def rel (q : ℝ → Config Bool) (s : ℝ) := q s true - q s false

lemma ref_of_regular {I : Set ℝ} {q u : ℝ → Config Bool} {M : ℝ}
    (h : Regular (fun _ => M/2) q u I) : Reference M (rel q) (rel u) I := by
  constructor
  · intro t ht
    have H := hasDerivAt_pi.mp (h.position t ht)
    exact (H true).fun_sub (H false)
  · intro t ht
    have H := hasDerivAt_pi.mp (h.velocity t ht)
    have e := (H true).fun_sub (H false)
    simp only [force,field,Fintype.sum_bool,sub_self,grav_zero,smul_zero,add_zero,zero_add] at e
    rw [show q t false - q t true = -(q t true - q t false) by abel, grav_neg,
      show (M/2) • -grav (q t true - q t false) - (M/2) • grav (q t true - q t false) =
        (-M) • grav (q t true - q t false) by module] at e
    exact e
  · intro t ht
    exact sub_ne_zero.mpr (fun h' => (by decide : true ≠ false) (h.free t ht h'))

def seed (y u : Space) : FullPhase Bool :=
  (fun i => if i then y else 0, fun i => if i then u else 0)

theorem seed_forward (hα : α = 1) {M : ℝ} (hM : 0 < M) (y u : Space)
    (he : 4*M ≤ ‖y‖ * ‖u‖^2) (hc : ‖y‖ * ‖u‖ / 2 ≤ ⟪y,u⟫) :
    Forward (fun _ => M/2) (seed y u) := by
  let z : FullPhase Bool := (fun i => if i then y else 0, fun i => if i then u else 0)
  have hy : y ≠ 0 := by intro e; simp [e] at he; linarith
  have hf : Function.Injective z.1 := by
    intro i j h
    cases i <;> cases j <;> simp_all only [z, Bool.false_eq_true, ↓reduceIte, Ne.symm hy]
  have hinit {q w : ℝ → Config Bool} (hz : (q 0,w 0) = z) :
      rel q 0 = y ∧ rel w 0 = u := by
    have h₁ : q 0 = z.1 := congrArg Prod.fst hz
    have h₂ : w 0 = z.2 := congrArg Prod.snd hz
    simp [rel,h₁,h₂,z]
  have hm : ∀ _ : Bool, 0 < M/2 := fun _ => half_pos hM
  have hgap (T : ℝ) : UniformGap (fun _ => M/2) z T (‖y‖/2) := by
    intro t q w ht hz hr
    obtain ⟨hq,hw⟩ := hinit hz
    have H := (ref_of_regular hr).growth hα hM (by rwa [hq,hw]) (by rwa [hq,hw]) ht.1
    rw [hq,hw] at H
    have h : ‖y‖/2 ≤ ‖q t true - q t false‖ :=
      le_trans (by linarith [mul_nonneg ht.1 (norm_nonneg u)]) H
    intro i j hij
    cases i <;> cases j
    · contradiction
    · exact h
    · rwa [norm_sub_rev]
    · contradiction
  exact forward_of_reaches (z := z) hm fun T ht =>
    (hgap T).reaches hm (half_pos (norm_pos_iff.mpr hy)) hf ht

theorem reference_exists (hα : α = 1) {M : ℝ} (hM : 0 < M) (y u : Space)
    (he : 4*M ≤ ‖y‖ * ‖u‖^2) (hc : ‖y‖ * ‖u‖ / 2 ≤ ⟪y,u⟫) :
    ∃ Y U : ℝ → Space, Y 0 = y ∧ U 0 = u ∧ Reference M Y U (Ici 0) := by
  obtain ⟨q,w,hz,hr⟩ := seed_forward hα hM y u he hc
  refine ⟨rel q,rel w,?_,?_,ref_of_regular hr⟩
  · have h : q 0 = (seed y u).1 := congrArg Prod.fst hz
    simp [rel,h,seed]
  · have h : w 0 = (seed y u).2 := congrArg Prod.snd hz
    simp [rel,h,seed]

/-- Relative velocity from Jacobi momentum. -/
def initialU (b : PairMass) (p : Space) := b.μ⁻¹ • p

lemma initialU_norm (b : PairMass) (p : Space) : ‖initialU b p‖ = ‖p‖ / b.μ := by
  rw [initialU, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr b.μ_pos), div_eq_inv_mul]

lemma reference_criteria {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hα : α = 1) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ v in atTop, ∀ z : FullPhase (Fin n), Function.Injective z.1 → outgoing hm c C v d z →
      let b := d.my hm
      let y := d.y hm z.1
      let u := initialU b (d.p hm z.2)
      4*b.total ≤ ‖y‖ * ‖u‖^2 ∧ ‖y‖ * ‖u‖ / 2 ≤ ⟪y,u⟫ := by
  let b := d.my hm
  let D := Real.sqrt b.μ
  have hμ := b.μ_pos
  have hD : 0 < D := Real.sqrt_pos.mpr hμ
  filter_upwards [eventual_projection d hm hα hc hC, eventually_gt_atTop 0,
    fast_impulse n (8 * D * b.total * b.μ^2 / c^2)] with v hp hv hfast z hf ho
  obtain ⟨hy,hu⟩ := hp z hf ho
  have hw := ho.2.2.2.2.2.2.2.2.1
  have hs : 0 < speedCut v := Real.rpow_pos_of_pos hv _
  dsimp only
  rw [initialU_norm]
  constructor
  · have hk : 8 * D * b.total * b.μ^2 / c^2 ≤
        2 * D * ‖d.y hm z.1‖ * (‖d.p hm z.2‖ / c)^2 :=
      hfast.trans (mul_le_mul hy (pow_le_pow_left₀ hs.le
        ((le_div_iff₀' hc).mpr hw) 2) (sq_nonneg _) (by positivity))
    change 4 * b.total ≤ _ * (‖d.p hm z.2‖ / b.μ)^2
    field_simp at hk ⊢
    linarith
  · rw [initialU, real_inner_smul_right, div_eq_mul_inv]
    convert mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hμ.le) using 1
    ring

end SixSeven.Flight
