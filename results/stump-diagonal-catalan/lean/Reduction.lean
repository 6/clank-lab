import G4Defs
import Mathlib.Analysis.Real.Sqrt

/-! The determinant part at m = 1, defined on the full quotient.
The ideal uses every joint invariant with zero constant term. -/
noncomputable section
namespace Stump

def quotientMap (z : ℂ) := Ideal.Quotient.mkₐ ℂ (hilbertIdeal z)

theorem stable (z : ℂ) (g : P →ₐ[ℂ] P)
    (fix : ∀ p, positive z p → g p = p) :
    ∀ p ∈ hilbertIdeal z, ((quotientMap z).comp g) p = 0 := by
  intro p hp
  change Ideal.Quotient.mk (hilbertIdeal z) (g p) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change p ∈ Submodule.span P {b | positive z b} at hp
  induction hp using Submodule.span_induction with
  | mem b hb => rw [fix b hb]; exact Ideal.subset_span hb
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb

def sDR (z : ℂ) : DR z →ₐ[ℂ] DR z :=
  Ideal.Quotient.liftₐ _ _ (stable z (sAct z) fun _ h => h.1)

def tDR (z : ℂ) : DR z →ₐ[ℂ] DR z :=
  Ideal.Quotient.liftₐ _ _ (stable z (tAct z) fun _ h => h.2.1)

/-- The determinant character takes the value z on both generators. -/
def detPart (z : ℂ) : Submodule ℂ (DR z) :=
  LinearMap.ker ((sDR z).toLinearMap - z • LinearMap.id) ⊓
  LinearMap.ker ((tDR z).toLinearMap - z • LinearMap.id)

theorem mem_detPart (z : ℂ) (x : DR z) :
    x ∈ detPart z ↔ sDR z x = z • x ∧ tDR z x = z • x := by
  simp only [detPart, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    AlgHom.toLinearMap_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

theorem detClass (z : ℂ) (p : P) (hs : sAct z p = z • p)
    (ht : tAct z p = z • p) : quotientMap z p ∈ detPart z := by
  rw [mem_detPart]
  change quotientMap z (sAct z p) = _ ∧ quotientMap z (tAct z p) = _
  simp only [hs, ht, map_smul, and_self]

/-- To kill the ideal it suffices to kill individual multiples of generators. -/
theorem kills (z : ℂ) (L : P →ₗ[ℂ] ℂ)
    (h : ∀ a b, positive z b → L (a * b) = 0)
    (x : P) (hx : x ∈ hilbertIdeal z) : L x = 0 := by
  suffices ∀ a : P, L (a * x) = 0 by simpa using this 1
  change x ∈ Submodule.span P {b | positive z b} at hx
  induction hx using Submodule.span_induction with
  | mem b hb => exact fun a => h a b hb
  | zero => simp
  | add _ _ _ _ ha hb => intro a; rw [mul_add, map_add, ha, hb, add_zero]
  | smul c b _ hb => intro a; rw [smul_eq_mul, ← mul_assoc, hb]

def Certificate (z : ℂ) : Prop :=
  ∃ (v : Fin 6 → P) (L : Fin 6 → P →ₗ[ℂ] ℂ),
    (∀ i, sAct z (v i) = z • v i ∧ tAct z (v i) = z • v i) ∧
    (∀ i j, L i (v j) = if i = j then 1 else 0) ∧
    ∀ i a b, positive z b → L i (a * b) = 0

theorem independent (z : ℂ) (h : Certificate z) :
    ∃ w : Fin 6 → detPart z, LinearIndependent ℂ w := by
  obtain ⟨v,L,heig,hdual,hann⟩ := h
  let w : Fin 6 → detPart z := fun i =>
    ⟨quotientMap z (v i), detClass z _ (heig i).1 (heig i).2⟩
  have hlin : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hq := congrArg (detPart z).subtype hc
    rw [map_sum, map_zero] at hq
    simp only [map_smul, Submodule.subtype_apply, w] at hq
    have hzero : quotientMap z (∑ j, c j • v j) = 0 := by
      simpa only [map_sum, map_smul] using hq
    have hk := kills z (L i) (hann i) _ (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
    simpa [map_sum, map_smul, hdual] using hk
  exact ⟨w,hlin⟩

theorem lower (z : ℂ) [Module.Finite ℂ (DR z)] (h : Certificate z) :
    5 < Module.finrank ℂ (detPart z) := by
  obtain ⟨_,hlin⟩ := independent z h
  have hdim := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hdim
  exact hdim

def zeta : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

theorem zeta_root : Root zeta := by
  have h : (Real.sqrt 3 : ℂ)^2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  unfold Root zeta
  linear_combination (Complex.I^2 / 4) * h + (3 / 4) * Complex.I_sq

/-- Stump's product in rank two at m = 1, with h the largest degree. -/
def catOne (d₁ d₂ : ℕ) : ℚ :=
  ((max d₁ d₂ : ℕ) + (d₁ : ℚ)) / d₁ * ((max d₁ d₂ : ℕ) + (d₂ : ℚ)) / d₂

theorem prediction : catOne 4 6 = 5 := by
  norm_num [catOne]

#print axioms independent
#print axioms lower
#print axioms prediction
#print axioms zeta_root
end Stump
