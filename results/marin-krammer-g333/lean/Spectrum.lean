import Sources

/- Only s₃ needs diagonalization. -/
namespace Marin.Rigidity
open Module Slot
open Explicit (Ix Mat exponential)
noncomputable section

variable {G F K : Type} [Group G] [Field F] [CharZero F] [Field K]

lemma exp0 (a : F) : PowerSeries.constantCoeff F (exponential a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [exponential, PowerSeries.coeff_rescale]

lemma exp1 (a : F) : PowerSeries.coeff F 1 (exponential a) = a := by
  simp [exponential, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]

lemma phases (m : F) (hm : m ≠ 1) (f : PowerSeries F →+* K) (hf : Function.Injective f) :
    let L := f (exponential m)
    let q := f (exponential 1)
    let r := f (exponential (-1))
    let u := f (exponential (-m/3))
    q*r = 1 ∧ L*u^3 = 1 ∧ L^2 - 1 - (q-r)*L ≠ 0 := by
  dsimp only
  have qr : f (exponential 1) * f (exponential (-1)) = 1 := by
    rw [← map_mul]
    simp only [exponential, PowerSeries.exp_mul_exp_eq_exp_add]
    simp
  refine ⟨qr, ?_, ?_⟩
  · rw [← map_pow, ← map_mul, pow_succ, pow_two]
    simp only [exponential, PowerSeries.exp_mul_exp_eq_exp_add]
    rw [show m + (-m/3 + -m/3 + -m/3) = 0 by ring]
    simp
  · have a : f (exponential m) ≠ f (exponential 1) := by
      intro h
      apply hm
      simpa only [exp1] using congrArg (PowerSeries.coeff F 1) (hf h)
    have b : f (exponential m) ≠ - f (exponential (-1)) := by
      intro h
      rw [← map_neg] at h
      have H := congrArg (PowerSeries.constantCoeff F) (hf h)
      norm_num [exp0] at H
    rw [show ∀ L q r : K, q*r = 1 → L^2-1-(q-r)*L = (L-q)*(L+r) from
      fun L q r e => by linear_combination e, ← sub_neg_eq_add]
    · exact mul_ne_zero (sub_ne_zero.mpr a) (sub_ne_zero.mpr b)
    · exact qr

variable {S : Module.End K (Vec K)} {L q r d : K}
def defect (S : Module.End K (Vec K)) (d : K) : Module.End K (Vec K) :=
  S*S - 1 - d • S

lemma defect_apply (S : Module.End K (Vec K)) (d : K) (x : Vec K) :
    defect S d x = S (S x) - x - d • S x := rfl

lemma simple {w : Vec K} (nd : L^2 - 1 - d*L ≠ 0)
    (h : ∀ z, ∃ a : K, defect S d z = a • w)
    (z : Vec K) (hz : S z = L • z) : ∃ a : K, z = a • w := by
  obtain ⟨a, ha⟩ := h z
  refine ⟨(L^2 - 1 - d*L)⁻¹ * a, ?_⟩
  rw [defect_apply, hz, map_smul, hz, smul_smul, smul_smul, ← pow_two] at ha
  rw [mul_smul, ← ha, show L^2 • z - z - (d*L) • z = (L^2 - 1 - d*L) • z by
    rw [sub_smul, sub_smul, one_smul], inv_smul_smul₀ nd]

-- Keep determinants polymorphic until after the diagonal calculation.
lemma eigen_det {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Module.End K (ι → K)) (b : Basis ι K (ι → K)) (a : ι → K)
    (hb : ∀ i, U (b i) = a i • b i) : LinearMap.det U = ∏ i, a i := by
  have mat : LinearMap.toMatrix b b U = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb, map_smul, Basis.repr_self, Matrix.diagonal_apply]
    by_cases e : i = j <;> simp [e, Finsupp.single_apply, Ne.symm]
  rw [← LinearMap.det_toMatrix b, mat, Matrix.det_diagonal]

lemma Spectrum.facts (spec : Spectrum S L q r) (qr : q*r = 1) :
    LinearMap.det S = L ∧
    ∃ w : Vec K, S w = L • w ∧ ∀ z, ∃ a : K, defect S (q-r) z = a • w := by
  obtain ⟨b, hb⟩ := spec
  constructor
  · rw [eigen_det S b _ hb]
    simp only [Ix, Fin.prod_univ_succ, Fin.prod_univ_zero]
    change L * (-r * (-r * (-r * (-r * (q * (q * (q * (q * 1)))))))) = L
    calc
      _ = L * (q*r)^4 := by ring
      _ = L := by rw [qr]; ring
  · refine ⟨b 0, hb 0, ?_⟩
    have he : defect S (q-r) =
        (b.coord 0).smulRight ((L^2-1-(q-r)*L) • b 0) := by
      apply b.ext
      intro i
      rw [defect_apply, hb, map_smul, hb, LinearMap.smulRight_apply, Basis.coord_apply,
          Basis.repr_self, Finsupp.single_apply, smul_smul, smul_smul]
      by_cases hi : i = 0
      · subst i
        simp only [eigen, if_true, one_smul, sub_smul, pow_two]
      · rw [if_neg hi, zero_smul]
        rw [show ∀ a : K, (a*a) • b i - b i - ((q-r)*a) • b i =
          (a*a-1-(q-r)*a) • b i by intro a; rw [sub_smul, sub_smul, one_smul]]
        suffices eigen L q r i * eigen L q r i - 1 - (q-r)*eigen L q r i = 0 by
          rw [this, zero_smul]
        unfold eigen
        rw [if_neg hi]
        split <;> linear_combination qr
    intro z
    rw [he, LinearMap.smulRight_apply, smul_smul]
    exact ⟨_, rfl⟩

end
end Marin.Rigidity
