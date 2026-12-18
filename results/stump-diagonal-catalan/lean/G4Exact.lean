import G4Char
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exact bidegree multiplicities for `G₄` at `m = 1` (`G4Exact.lean`, `prop:g4`)

Proves `Stump.prop_g4`:
  `Module.finrank ℂ (g4ComponentBideg a b) = if (a, b) ∈ witnessBidegrees then 1 else 0`
for all `(a, b) ∈ ℕ²`, using:
- Degree-9 cutoff (`Bidegree.finrank_g4ComponentBideg_eq_zero_of_cutoff`) for `a ≥ 9 ∨ b ≥ 9`,
- Exact character table (`G4Char.dim_DBideg`) for the 48 bidegrees with `dMult a b = 0`,
- Separating witness functionals (`Sep.sep_bideg`) for the 6 bidegrees in `witnessBidegrees`,
- Exact orbit-sum-product evaluations in `ℤ[ζ]` reduced mod `1009` (`ζ ↦ 374`) with explicit
  inverse matrices checked in the Lean kernel (`by decide`, zero `native_decide`) for the
  remaining 27 vanishing bidegrees.
-/

noncomputable section
set_option maxHeartbeats 800000
namespace Stump
open MvPolynomial Matrix
open scoped BigOperators

/-- The six bidegrees where `M^(1)(G₄)_{a,b}` is 1-dimensional. -/
def witnessBidegrees : Finset (ℕ × ℕ) :=
  {(0, 4), (2, 2), (2, 4), (3, 1), (5, 1), (8, 0)}

/-! ### Eisenstein integer ring `ℤ[ζ]` with homomorphisms to `ℂ` and `ZMod 1009` -/

/-- Eisenstein integer `re + im * ζ` where `ζ² + ζ + 1 = 0`. -/
@[ext]
structure Eis where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace Eis

instance : Zero Eis := ⟨⟨0, 0⟩⟩
instance : One Eis := ⟨⟨1, 0⟩⟩
instance : Add Eis := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg Eis := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub Eis := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul Eis := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
instance : NatCast Eis := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast Eis := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : Eis).re = 0 := rfl
@[simp] lemma zero_im : (0 : Eis).im = 0 := rfl
@[simp] lemma one_re : (1 : Eis).re = 1 := rfl
@[simp] lemma one_im : (1 : Eis).im = 0 := rfl
@[simp] lemma add_re (x y : Eis) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : Eis) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : Eis) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : Eis) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : Eis) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : Eis) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : Eis) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : Eis) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : Eis).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : Eis).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : Eis).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : Eis).im = 0 := rfl

instance : CommRing Eis where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := rfl
  intCast_negSucc n := by ext <;> simp; omega

def ofRaw (x : Raw) : Eis := ⟨x.1, x.2⟩

/-- Embedding `ℤ[ζ] ↪ ℂ` sending `ζ ↦ zeta`. -/
def toComplex : Eis →+* ℂ where
  toFun x := (x.re : ℂ) + (x.im : ℂ) * zeta
  map_one' := by change ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * zeta = 1; norm_num
  map_mul' x y := by
    have hz : zeta ^ 2 + zeta + 1 = 0 := zeta_root
    change ((x.re * y.re - x.im * y.im : ℤ) : ℂ) +
        ((x.re * y.im + x.im * y.re - x.im * y.im : ℤ) : ℂ) * zeta =
      ((x.re : ℂ) + (x.im : ℂ) * zeta) * ((y.re : ℂ) + (y.im : ℂ) * zeta)
    push_cast
    linear_combination -(x.im : ℂ) * (y.im : ℂ) * hz
  map_zero' := by change ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * zeta = 0; norm_num
  map_add' x y := by
    change ((x.re + y.re : ℤ) : ℂ) + ((x.im + y.im : ℤ) : ℂ) * zeta = _
    push_cast; ring

lemma toComplex_ofRaw (x : Raw) : toComplex (ofRaw x) = evalRaw zeta x := rfl

lemma toComplex_injective : Function.Injective toComplex := by
  intro x y h
  have hraw : evalRaw zeta (x.re, x.im) = evalRaw zeta (y.re, y.im) := h
  have hp := evalRaw_injective zeta zeta_root hraw
  ext
  · exact congrArg Prod.fst hp
  · exact congrArg Prod.snd hp

/-- Reduction `ℤ[ζ] →+* ZMod 1009` sending `ζ ↦ 374` (`374² + 374 + 1 = 139 * 1009 ≡ 0`). -/
def toZMod : Eis →+* ZMod 1009 where
  toFun x := (x.re : ZMod 1009) + (x.im : ZMod 1009) * (374 : ZMod 1009)
  map_one' := by change ((1 : ℤ) : ZMod 1009) + ((0 : ℤ) : ZMod 1009) * 374 = 1; decide
  map_mul' x y := by
    have h374 : (374 : ZMod 1009) ^ 2 + (374 : ZMod 1009) + 1 = 0 := by decide
    change ((x.re * y.re - x.im * y.im : ℤ) : ZMod 1009) +
        ((x.re * y.im + x.im * y.re - x.im * y.im : ℤ) : ZMod 1009) * 374 =
      ((x.re : ZMod 1009) + (x.im : ZMod 1009) * 374) *
      ((y.re : ZMod 1009) + (y.im : ZMod 1009) * 374)
    push_cast
    linear_combination -(x.im : ZMod 1009) * (y.im : ZMod 1009) * h374
  map_zero' := by change ((0 : ℤ) : ZMod 1009) + ((0 : ℤ) : ZMod 1009) * 374 = 0; decide
  map_add' x y := by
    change ((x.re + y.re : ℤ) : ZMod 1009) + ((x.im + y.im : ℤ) : ZMod 1009) * 374 = _
    push_cast; ring

end Eis

/-! ### Orbit-sum products in `B_+ · D ⊆ DBideg a b ⊓ hilbertIdeal zeta` -/

/-- Specification of an orbit-sum product `orbB(e₀,e₁,e₂,e₃) * orbD(f₀,f₁,f₂,f₃)`. -/
structure ProdSpec where
  e₀ : ℕ
  e₁ : ℕ
  e₂ : ℕ
  e₃ : ℕ
  f₀ : ℕ
  f₁ : ℕ
  f₂ : ℕ
  f₃ : ℕ
  deriving DecidableEq

/-- A natural-number evaluation point `(x₀, x₁, y₀, y₁) ∈ ℕ⁴`. -/
structure EvalPt where
  x₀ : ℕ
  x₁ : ℕ
  y₀ : ℕ
  y₁ : ℕ
  deriving DecidableEq

def ptFun (pt : EvalPt) : Fin 4 → ℂ :=
  ![(pt.x₀ : ℂ), (pt.x₁ : ℂ), (pt.y₀ : ℂ), (pt.y₁ : ℂ)]

def monP (e₀ e₁ e₂ e₃ : ℕ) : P :=
  (X 0 : P) ^ e₀ * (X 1 : P) ^ e₁ * (X 2 : P) ^ e₂ * (X 3 : P) ^ e₃

lemma monP_mem_bidegP (e₀ e₁ e₂ e₃ : ℕ) : monP e₀ e₁ e₂ e₃ ∈ bidegP (e₀ + e₁) (e₂ + e₃) := by
  have h0 := pow_mem_bidegP X_mem_bidegP_0 e₀
  have h1 := pow_mem_bidegP X_mem_bidegP_1 e₁
  have h2 := pow_mem_bidegP X_mem_bidegP_2 e₂
  have h3 := pow_mem_bidegP X_mem_bidegP_3 e₃
  simpa [monP] using mul_mem_bidegP (mul_mem_bidegP (mul_mem_bidegP h0 h1) h2) h3

/-- Unnormalized trivial-character orbit sum `∑_{g ∈ G₄} g(m)`. -/
def orbB (e₀ e₁ e₂ e₃ : ℕ) : P :=
  ∑ idx : Fin 24, diagonal (evalMat zeta (rawTable idx)) (monP e₀ e₁ e₂ e₃)

/-- Unnormalized determinantal orbit sum `∑_{g ∈ G₄} det(g⁻¹) g(m)`. -/
def orbD (f₀ f₁ f₂ f₃ : ℕ) : P :=
  ∑ idx : Fin 24,
    (evalMat zeta (rawTable (inverseIndex idx))).det •
      diagonal (evalMat zeta (rawTable idx)) (monP f₀ f₁ f₂ f₃)

/-- Product `orbB(e) * orbD(f)` lying in `B_+ · D`. -/
def orbProd (s : ProdSpec) : P :=
  orbB s.e₀ s.e₁ s.e₂ s.e₃ * orbD s.f₀ s.f₁ s.f₂ s.f₃

lemma orbB_mem_bidegP (e₀ e₁ e₂ e₃ : ℕ) : orbB e₀ e₁ e₂ e₃ ∈ bidegP (e₀ + e₁) (e₂ + e₃) := by
  unfold orbB
  exact Submodule.sum_mem _ fun _ _ => diagonal_mem_bidegP _ (monP_mem_bidegP e₀ e₁ e₂ e₃)

lemma orbB_fixed (e₀ e₁ e₂ e₃ : ℕ) :
    sAct zeta (orbB e₀ e₁ e₂ e₃) = orbB e₀ e₁ e₂ e₃ ∧
    tAct zeta (orbB e₀ e₁ e₂ e₃) = orbB e₀ e₁ e₂ e₃ := by
  let := groupEnumeration
  have heq : orbB e₀ e₁ e₂ e₃ = ∑ g : G4 zeta, diagonal g.val (monP e₀ e₁ e₂ e₃) := by
    unfold orbB
    exact Fintype.sum_equiv (g4Equiv zeta zeta_root)
      (fun idx => diagonal (evalMat zeta (rawTable idx)) (monP e₀ e₁ e₂ e₃))
      (fun g => diagonal g.val (monP e₀ e₁ e₂ e₃))
      (fun _ => rfl)
  have hdiag : ∀ h : G4 zeta, diagonal h.val (orbB e₀ e₁ e₂ e₃) = orbB e₀ e₁ e₂ e₃ := fun h => by
    rw [heq, map_sum]
    apply Fintype.sum_equiv (leftTranslation zeta_root h)
    intro g
    change diagonal h.val (diagonal g.val (monP e₀ e₁ e₂ e₃)) =
      diagonal (h.val * g.val) (monP e₀ e₁ e₂ e₃)
    rw [diagonal_mul, AlgHom.comp_apply]
  constructor
  · rw [← actS zeta_root]
    exact hdiag ⟨S zeta, Submonoid.subset_closure (by simp)⟩
  · rw [← actT zeta_root]
    exact hdiag ⟨T zeta, Submonoid.subset_closure (by simp)⟩

lemma orbB_mem_hilbertIdeal {e₀ e₁ e₂ e₃ : ℕ} (hpos : 0 < e₀ + e₁ + e₂ + e₃) :
    orbB e₀ e₁ e₂ e₃ ∈ hilbertIdeal zeta := by
  apply Ideal.subset_span
  have hfix := orbB_fixed e₀ e₁ e₂ e₃
  refine ⟨hfix.1, hfix.2, ?_⟩
  rw [MvPolynomial.constantCoeff_eq]
  by_contra hne
  have hsupp : (0 : Fin 4 →₀ ℕ) ∈ (orbB e₀ e₁ e₂ e₃).support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hdeg := orbB_mem_bidegP e₀ e₁ e₂ e₃ 0 hsupp
  simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero] at hdeg
  omega

lemma orbD_eq_smul_eDetP (f₀ f₁ f₂ f₃ : ℕ) :
    orbD f₀ f₁ f₂ f₃ = (24 : ℂ) • eDetP (monP f₀ f₁ f₂ f₃) := by
  let := groupEnumeration
  rw [eDetP_apply, smul_smul, Fintype.card_eq_nat_card, (groupFacts zeta zeta_root).2.1]
  have hcancel : (24 : ℂ) * ((24 : ℕ) : ℂ)⁻¹ = 1 := by norm_num
  rw [hcancel, one_smul]
  unfold orbD
  refine Fintype.sum_equiv (g4Equiv zeta zeta_root)
    (fun idx => (evalMat zeta (rawTable (inverseIndex idx))).det •
      diagonal (evalMat zeta (rawTable idx)) (monP f₀ f₁ f₂ f₃))
    (fun g => (g.val.det)⁻¹ • diagonal g.val (monP f₀ f₁ f₂ f₃)) ?_
  intro idx
  change (evalMat zeta (rawTable (inverseIndex idx))).det •
      diagonal (evalMat zeta (rawTable idx)) (monP f₀ f₁ f₂ f₃) =
    ((evalMat zeta (rawTable idx)).det)⁻¹ •
      diagonal (evalMat zeta (rawTable idx)) (monP f₀ f₁ f₂ f₃)
  have hinv := evalMat_inv_eq idx
  have hdet : (evalMat zeta (rawTable (inverseIndex idx))).det =
      ((evalMat zeta (rawTable idx)).det)⁻¹ := by
    rw [← hinv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hdet]

lemma orbD_mem_DBideg (f₀ f₁ f₂ f₃ : ℕ) : orbD f₀ f₁ f₂ f₃ ∈ DBideg (f₀ + f₁) (f₂ + f₃) := by
  rw [orbD_eq_smul_eDetP]
  exact Submodule.smul_mem _ _ (eDetP_mem_DBideg (monP_mem_bidegP f₀ f₁ f₂ f₃))

lemma orbProd_mem_DBideg {s : ProdSpec} {a b : ℕ}
    (ha : s.e₀ + s.e₁ + s.f₀ + s.f₁ = a) (hb : s.e₂ + s.e₃ + s.f₂ + s.f₃ = b) :
    orbProd s ∈ DBideg a b := by
  rw [mem_DBideg]
  have hBdeg := orbB_mem_bidegP s.e₀ s.e₁ s.e₂ s.e₃
  have hBfix := orbB_fixed s.e₀ s.e₁ s.e₂ s.e₃
  have hD := mem_DBideg.mp (orbD_mem_DBideg s.f₀ s.f₁ s.f₂ s.f₃)
  refine ⟨?_, ?_, ?_⟩
  · have hm := mul_mem_bidegP hBdeg hD.1
    simpa [orbProd, ← ha, ← hb, add_assoc] using hm
  · unfold orbProd
    rw [map_mul, hBfix.1, hD.2.1, mul_smul_comm]
  · unfold orbProd
    rw [map_mul, hBfix.2, hD.2.2, mul_smul_comm]

lemma orbProd_mem_hilbertIdeal {s : ProdSpec} (hpos : 0 < s.e₀ + s.e₁ + s.e₂ + s.e₃) :
    orbProd s ∈ hilbertIdeal zeta :=
  Ideal.mul_mem_right _ _ (orbB_mem_hilbertIdeal hpos)

/-! ### Generic ring evaluation and pre-tabulated `Nat`-mod-1009 checker -/

def evalMonAt {R : Type*} [CommRing R] (φ : Eis →+* R) (idx : Fin 24)
    (e₀ e₁ e₂ e₃ : ℕ) (pt : EvalPt) : R :=
  let g := rawTable idx
  let gi := rawTable (inverseIndex idx)
  (φ (Eis.ofRaw gi.a) * (pt.x₀ : R) + φ (Eis.ofRaw gi.b) * (pt.x₁ : R)) ^ e₀ *
  (φ (Eis.ofRaw gi.c) * (pt.x₀ : R) + φ (Eis.ofRaw gi.d) * (pt.x₁ : R)) ^ e₁ *
  (φ (Eis.ofRaw g.a) * (pt.y₀ : R) + φ (Eis.ofRaw g.c) * (pt.y₁ : R)) ^ e₂ *
  (φ (Eis.ofRaw g.b) * (pt.y₀ : R) + φ (Eis.ofRaw g.d) * (pt.y₁ : R)) ^ e₃

def evalOrbB {R : Type*} [CommRing R] (φ : Eis →+* R)
    (e₀ e₁ e₂ e₃ : ℕ) (pt : EvalPt) : R :=
  ∑ idx : Fin 24, evalMonAt φ idx e₀ e₁ e₂ e₃ pt

def evalOrbD {R : Type*} [CommRing R] (φ : Eis →+* R)
    (f₀ f₁ f₂ f₃ : ℕ) (pt : EvalPt) : R :=
  ∑ idx : Fin 24,
    φ (Eis.ofRaw (rawDet (rawTable (inverseIndex idx)))) * evalMonAt φ idx f₀ f₁ f₂ f₃ pt

def evalOrbProd {R : Type*} [CommRing R] (φ : Eis →+* R)
    (s : ProdSpec) (pt : EvalPt) : R :=
  evalOrbB φ s.e₀ s.e₁ s.e₂ s.e₃ pt * evalOrbD φ s.f₀ s.f₁ s.f₂ s.f₃ pt

lemma map_evalOrbProd {R S : Type*} [CommRing R] [CommRing S]
    (φ : Eis →+* R) (f : R →+* S) (s : ProdSpec) (pt : EvalPt) :
    f (evalOrbProd φ s pt) = evalOrbProd (f.comp φ) s pt := by
  simp only [evalOrbProd, evalOrbB, evalOrbD, evalMonAt, map_sum, map_mul, map_pow, map_add,
    map_natCast, RingHom.comp_apply]

lemma eval_orbProd_eq (s : ProdSpec) (pt : EvalPt) :
    MvPolynomial.eval (ptFun pt) (orbProd s) = evalOrbProd Eis.toComplex s pt := by
  have hmon : ∀ idx : Fin 24, ∀ e₀ e₁ e₂ e₃ : ℕ,
      MvPolynomial.eval (ptFun pt) (diagonal (evalMat zeta (rawTable idx)) (monP e₀ e₁ e₂ e₃)) =
        evalMonAt Eis.toComplex idx e₀ e₁ e₂ e₃ pt := fun idx e₀ e₁ e₂ e₃ => by
    unfold monP
    simp only [map_mul, map_pow]
    simp only [diagonal, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_add, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, ptFun]
    rw [evalMat_inv_eq idx]
    simp only [evalMat]
    rfl
  unfold orbProd evalOrbProd orbB orbD evalOrbB evalOrbD
  rw [map_mul, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun idx _ => hmon idx s.e₀ s.e₁ s.e₂ s.e₃
  · refine Finset.sum_congr rfl fun idx _ => ?_
    rw [smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hmon idx s.f₀ s.f₁ s.f₂ s.f₃,
      Eis.toComplex_ofRaw, eval_det zeta zeta_root]

/-! ### Fast pure-`Nat` mod-1009 table and kernel `decide` checker -/

structure ModRow where
  ga : ℕ
  gb : ℕ
  gc : ℕ
  gd : ℕ
  gia : ℕ
  gib : ℕ
  gic : ℕ
  gid : ℕ
  detgi : ℕ
  deriving DecidableEq

def rawMod (x : Raw) : ℕ := ((x.1 + x.2 * 374) % 1009).toNat

def g4ModTable : Fin 24 → ModRow := ![
  ⟨1, 0, 0, 1, 1, 0, 0, 1, 1⟩,
  ⟨374, 1, 0, 1, 634, 375, 0, 1, 634⟩,
  ⟨1, 0, 635, 374, 1, 0, 1, 634, 634⟩,
  ⟨634, 375, 0, 1, 374, 1, 0, 1, 374⟩,
  ⟨0, 374, 635, 374, 634, 375, 634, 0, 374⟩,
  ⟨374, 1, 375, 0, 0, 635, 1, 634, 374⟩,
  ⟨1, 0, 1, 634, 1, 0, 635, 374, 374⟩,
  ⟨635, 1008, 635, 374, 374, 1, 374, 635, 1⟩,
  ⟨0, 374, 375, 0, 0, 635, 634, 0, 1⟩,
  ⟨375, 634, 1, 634, 634, 375, 1008, 375, 1⟩,
  ⟨634, 375, 1008, 375, 375, 634, 1, 634, 1⟩,
  ⟨374, 1, 374, 635, 635, 1008, 635, 374, 1⟩,
  ⟨375, 634, 375, 0, 0, 635, 374, 635, 634⟩,
  ⟨0, 635, 1, 634, 374, 1, 375, 0, 634⟩,
  ⟨0, 374, 1008, 375, 635, 1008, 634, 0, 634⟩,
  ⟨1008, 0, 374, 635, 1008, 0, 1008, 375, 634⟩,
  ⟨635, 1008, 0, 1008, 375, 634, 0, 1008, 634⟩,
  ⟨634, 375, 634, 0, 0, 374, 635, 374, 634⟩,
  ⟨1008, 0, 1008, 375, 1008, 0, 374, 635, 374⟩,
  ⟨0, 635, 374, 635, 375, 634, 375, 0, 374⟩,
  ⟨375, 634, 0, 1008, 635, 1008, 0, 1008, 374⟩,
  ⟨635, 1008, 634, 0, 0, 374, 1008, 375, 374⟩,
  ⟨1008, 0, 0, 1008, 1008, 0, 0, 1008, 1⟩,
  ⟨0, 635, 634, 0, 0, 374, 375, 0, 1⟩
]

private lemma g4ModTable_eq : ∀ idx : Fin 24,
    g4ModTable idx =
      ⟨rawMod (rawTable idx).a, rawMod (rawTable idx).b,
       rawMod (rawTable idx).c, rawMod (rawTable idx).d,
       rawMod (rawTable (inverseIndex idx)).a, rawMod (rawTable (inverseIndex idx)).b,
       rawMod (rawTable (inverseIndex idx)).c, rawMod (rawTable (inverseIndex idx)).d,
       rawMod (rawDet (rawTable (inverseIndex idx)))⟩ := by
  decide

def powMod (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (powMod a k * a) % 1009

def evalMonMod (idx : Fin 24) (e₀ e₁ e₂ e₃ : ℕ) (pt : EvalPt) : ℕ :=
  let r := g4ModTable idx
  let u0 := (r.gia * pt.x₀ + r.gib * pt.x₁) % 1009
  let u1 := (r.gic * pt.x₀ + r.gid * pt.x₁) % 1009
  let v0 := (r.ga * pt.y₀ + r.gc * pt.y₁) % 1009
  let v1 := (r.gb * pt.y₀ + r.gd * pt.y₁) % 1009
  ((((powMod u0 e₀ * powMod u1 e₁) % 1009) * powMod v0 e₂) % 1009 * powMod v1 e₃) % 1009

def evalOrbBMod (e₀ e₁ e₂ e₃ : ℕ) (pt : EvalPt) : ℕ :=
  (List.finRange 24).foldl (fun acc idx => (acc + evalMonMod idx e₀ e₁ e₂ e₃ pt) % 1009) 0

def evalOrbDMod (f₀ f₁ f₂ f₃ : ℕ) (pt : EvalPt) : ℕ :=
  (List.finRange 24).foldl (fun acc idx =>
    (acc + (g4ModTable idx).detgi * evalMonMod idx f₀ f₁ f₂ f₃ pt) % 1009) 0

def evalOrbProdMod (s : ProdSpec) (pt : EvalPt) : ℕ :=
  (evalOrbBMod s.e₀ s.e₁ s.e₂ s.e₃ pt * evalOrbDMod s.f₀ s.f₁ s.f₂ s.f₃ pt) % 1009

lemma natCast_rawMod (x : Raw) : (rawMod x : ZMod 1009) = Eis.toZMod (Eis.ofRaw x) := by
  unfold rawMod Eis.toZMod Eis.ofRaw
  have hnn : 0 ≤ (x.1 + x.2 * 374) % (1009 : ℤ) := Int.emod_nonneg _ (by decide)
  have hcast : (((x.1 + x.2 * 374) % (1009 : ℤ)).toNat : ZMod 1009) =
      (((x.1 + x.2 * 374) % (1009 : ℤ) : ℤ) : ZMod 1009) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [hcast]
  have hmod : (((x.1 + x.2 * 374) % ((1009 : ℕ) : ℤ) : ℤ) : ZMod 1009) =
      ((x.1 + x.2 * 374 : ℤ) : ZMod 1009) := ZMod.intCast_mod (x.1 + x.2 * 374) 1009
  change (((x.1 + x.2 * 374) % ((1009 : ℕ) : ℤ) : ℤ) : ZMod 1009) = _
  rw [hmod]
  push_cast
  rfl

lemma natCast_powMod (a k : ℕ) : (powMod a k : ZMod 1009) = (a : ZMod 1009) ^ k := by
  induction k with
  | zero => simp [powMod]
  | succ k ih =>
    simp only [powMod, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ]

lemma natCast_foldl_add_mod {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    ((l.foldl (fun acc x => (acc + f x) % 1009) init : ℕ) : ZMod 1009) =
      (init : ZMod 1009) + (l.map fun x => (f x : ZMod 1009)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, ZMod.natCast_mod, Nat.cast_add]
    ring

lemma natCast_evalMonMod (idx : Fin 24) (e₀ e₁ e₂ e₃ : ℕ) (pt : EvalPt) :
    (evalMonMod idx e₀ e₁ e₂ e₃ pt : ZMod 1009) = evalMonAt Eis.toZMod idx e₀ e₁ e₂ e₃ pt := by
  simp only [evalMonMod, evalMonAt, g4ModTable_eq idx, ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_add, natCast_powMod, natCast_rawMod]

lemma natCast_evalOrbProdMod (s : ProdSpec) (pt : EvalPt) :
    (evalOrbProdMod s pt : ZMod 1009) = evalOrbProd Eis.toZMod s pt := by
  rw [evalOrbProdMod, evalOrbProd, ZMod.natCast_mod, Nat.cast_mul]
  apply congrArg₂ (· * ·)
  · rw [evalOrbBMod, evalOrbB, natCast_foldl_add_mod, Nat.cast_zero, zero_add, Fin.sum_univ_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro idx _
    exact natCast_evalMonMod idx s.e₀ s.e₁ s.e₂ s.e₃ pt
  · rw [evalOrbDMod, evalOrbD, natCast_foldl_add_mod, Nat.cast_zero, zero_add, Fin.sum_univ_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro idx _
    rw [Nat.cast_mul, g4ModTable_eq idx, natCast_rawMod, natCast_evalMonMod]

/-- Pure computable Boolean certificate check: evaluates each `(i, k)` entry once against `mval`,
then checks `mval * inv ≡ I (mod 1009)`. -/
def checkVanishCert {r : ℕ} (a b : ℕ) (specs : Fin r → ProdSpec)
    (pts : Fin r → EvalPt) (mval inv : Fin r → Fin r → ℕ) : Bool :=
  let specsOk := (List.finRange r).all fun i =>
    let s := specs i
    (0 < s.e₀ + s.e₁ + s.e₂ + s.e₃) &&
    (s.e₀ + s.e₁ + s.f₀ + s.f₁ == a) &&
    (s.e₂ + s.e₃ + s.f₂ + s.f₃ == b)
  let matOk := (List.finRange r).all fun i =>
    (List.finRange r).all fun k =>
      evalOrbProdMod (specs i) (pts k) == mval i k
  let invOk := (List.finRange r).all fun i =>
    (List.finRange r).all fun j =>
      let acc := (List.finRange r).foldl (fun acc k =>
        (acc + mval i k * inv k j) % 1009) 0
      acc == (if i == j then 1 else 0)
  specsOk && matOk && invOk

/-- Master theorem: a passing mod-1009 certificate proves `finrank (g4ComponentBideg a b) = 0`. -/
theorem vanish_of_cert (r : ℕ) (a b : Fin 9) (hr : dMult a.1 b.1 = r)
    (specs : Fin r → ProdSpec) (pts : Fin r → EvalPt) (mval inv : Fin r → Fin r → ℕ)
    (hcert : checkVanishCert a.1 b.1 specs pts mval inv = true) :
    Module.finrank ℂ (g4ComponentBideg a.1 b.1) = 0 := by
  unfold checkVanishCert at hcert
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left,
    decide_eq_true_eq, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨hspecs, hmat⟩, hinv_check⟩
  let M : Matrix (Fin r) (Fin r) Eis := Matrix.of fun i k =>
    evalOrbProd (RingHom.id Eis) (specs i) (pts k)
  let N : Matrix (Fin r) (Fin r) (ZMod 1009) := Matrix.of fun k j => (inv k j : ZMod 1009)
  have hMN : M.map Eis.toZMod * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hrow := hinv_check i j
    have hcast := congrArg (fun n : ℕ => (n : ZMod 1009)) hrow
    rw [natCast_foldl_add_mod, Nat.cast_zero, zero_add] at hcast
    have hsum : ((List.finRange r).map fun k =>
        ((mval i k * inv k j : ℕ) : ZMod 1009)).sum =
        ∑ k : Fin r, (M.map Eis.toZMod) i k * N k j := by
      rw [Fin.sum_univ_def]
      congr 1
      apply List.map_congr_left
      intro k _
      rw [← hmat i k]
      simp only [Nat.cast_mul, natCast_evalOrbProdMod, Matrix.map_apply, Matrix.of_apply, M, N]
      rw [map_evalOrbProd, RingHom.comp_id]
    rw [hsum] at hcast
    rw [hcast]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdet_zmod : (M.map Eis.toZMod).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMN
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact (by decide : (0 : ZMod 1009) ≠ 1) h1
  have hdet_eis : M.det ≠ 0 := by
    intro h0
    apply hdet_zmod
    change (Eis.toZMod.mapMatrix M).det = 0
    rw [← RingHom.map_det Eis.toZMod M, h0, map_zero]
  have hdet_C : (M.map Eis.toComplex).det ≠ 0 := by
    change (Eis.toComplex.mapMatrix M).det ≠ 0
    rw [← RingHom.map_det Eis.toComplex M]
    intro h0
    exact hdet_eis (Eis.toComplex_injective (by simpa using h0))
  let v : Fin r → P := fun i => orbProd (specs i)
  have hv_eval : ∀ i k : Fin r,
      MvPolynomial.eval (ptFun (pts k)) (v i) = (M.map Eis.toComplex) i k := fun i k => by
    simp only [v, M, Matrix.map_apply, Matrix.of_apply, eval_orbProd_eq, map_evalOrbProd,
      RingHom.comp_id]
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : c ᵥ* (M.map Eis.toComplex) = 0 := by
      ext k
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hev := congrArg (MvPolynomial.eval (ptFun (pts k))) hc
      rw [map_zero, map_sum] at hev
      have hterm : ∀ i : Fin r,
          MvPolynomial.eval (ptFun (pts k)) (c i • v i) = c i * (M.map Eis.toComplex) i k := fun i => by
        rw [smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hv_eval i k]
      simp_rw [hterm] at hev
      exact hev
    have hunit : IsUnit (M.map Eis.toComplex).det := isUnit_iff_ne_zero.mpr hdet_C
    have hc0 : c = 0 := by
      calc c = c ᵥ* (1 : Matrix (Fin r) (Fin r) ℂ) := by simp
        _ = c ᵥ* (M.map Eis.toComplex * (M.map Eis.toComplex)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hunit]
        _ = (c ᵥ* M.map Eis.toComplex) ᵥ* (M.map Eis.toComplex)⁻¹ := by
              rw [Matrix.vecMul_vecMul]
        _ = 0 := by rw [hmul, Matrix.zero_vecMul]
    exact fun i => congrFun hc0 i
  have hv_D : ∀ i : Fin r, v i ∈ DBideg a.1 b.1 := fun i =>
    orbProd_mem_DBideg (hspecs i).1.2 (hspecs i).2
  have hv_I : ∀ i : Fin r, v i ∈ hilbertIdeal zeta := fun i =>
    orbProd_mem_hilbertIdeal (hspecs i).1.1
  let u : Fin r → DBideg a.1 b.1 := fun i => ⟨v i, hv_D i⟩
  have hu_li : LinearIndependent ℂ u :=
    LinearIndependent.of_comp (DBideg a.1 b.1).subtype hv_li
  have hspan_top : Submodule.span ℂ (Set.range u) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hu_li, Fintype.card_fin, dim_DBideg a b, hr]
  apply finrank_g4ComponentBideg_eq_zero_of_le_ideal
  intro p hp
  have hmem : (⟨p, hp⟩ : DBideg a.1 b.1) ∈ Submodule.span ℂ (Set.range u) := by
    rw [hspan_top]; trivial
  have hsub : Submodule.span ℂ (Set.range u) ≤
      ((hilbertIdeal zeta).restrictScalars ℂ).comap (DBideg a.1 b.1).subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hv_I i
  exact hsub hmem

/-! ### The 27 vanishing bidegree certificates -/

private lemma vanish_0_8 : Module.finrank ℂ (g4ComponentBideg 0 8) = 0 :=
  vanish_of_cert 1 ⟨0, by decide⟩ ⟨8, by decide⟩ rfl
    ![⟨0, 0, 3, 1, 0, 0, 4, 0⟩]
    ![⟨2, 6, 9, 9⟩]
    ![![669]]
    ![![917]]
    (by decide)

private lemma vanish_1_5 : Module.finrank ℂ (g4ComponentBideg 1 5) = 0 :=
  vanish_of_cert 1 ⟨1, by decide⟩ ⟨5, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 0, 0, 4, 0⟩]
    ![⟨2, 6, 9, 9⟩]
    ![![341]]
    ![![793]]
    (by decide)

private lemma vanish_1_7 : Module.finrank ℂ (g4ComponentBideg 1 7) = 0 :=
  vanish_of_cert 1 ⟨1, by decide⟩ ⟨7, by decide⟩ rfl
    ![⟨1, 0, 3, 0, 0, 0, 4, 0⟩]
    ![⟨2, 6, 9, 9⟩]
    ![![498]]
    ![![776]]
    (by decide)

private lemma vanish_2_6 : Module.finrank ℂ (g4ComponentBideg 2 6) = 0 :=
  vanish_of_cert 2 ⟨2, by decide⟩ ⟨6, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 1, 0, 5, 0⟩, ⟨0, 0, 3, 1, 2, 0, 2, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩]
    ![![280, 212], ![767, 575]]
    ![![618, 911], ![683, 415]]
    (by decide)

private lemma vanish_2_8 : Module.finrank ℂ (g4ComponentBideg 2 8) = 0 :=
  vanish_of_cert 2 ⟨2, by decide⟩ ⟨8, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 1, 0, 7, 0⟩, ⟨0, 0, 3, 1, 2, 0, 4, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩]
    ![![463, 165], ![635, 953]]
    ![![432, 408], ![286, 176]]
    (by decide)

private lemma vanish_3_3 : Module.finrank ℂ (g4ComponentBideg 3 3) = 0 :=
  vanish_of_cert 1 ⟨3, by decide⟩ ⟨3, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 2, 0, 2, 0⟩]
    ![⟨2, 6, 9, 9⟩]
    ![![308]]
    ![![914]]
    (by decide)

private lemma vanish_3_5 : Module.finrank ℂ (g4ComponentBideg 3 5) = 0 :=
  vanish_of_cert 2 ⟨3, by decide⟩ ⟨5, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 2, 0, 4, 0⟩, ⟨0, 0, 3, 1, 3, 0, 1, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩]
    ![![476, 574], ![315, 465]]
    ![![804, 329], ![562, 810]]
    (by decide)

private lemma vanish_3_7 : Module.finrank ℂ (g4ComponentBideg 3 7) = 0 :=
  vanish_of_cert 3 ⟨3, by decide⟩ ⟨7, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 2, 0, 6, 0⟩, ⟨1, 0, 1, 0, 2, 0, 5, 1⟩, ⟨1, 0, 3, 0, 2, 0, 4, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩, ⟨9, 8, 8, 4⟩]
    ![![593, 172, 118], ![389, 271, 366], ![346, 519, 471]]
    ![![691, 65, 87], ![49, 191, 407], ![321, 498, 141]]
    (by decide)

private lemma vanish_4_2 : Module.finrank ℂ (g4ComponentBideg 4 2) = 0 :=
  vanish_of_cert 1 ⟨4, by decide⟩ ⟨2, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 3, 0, 1, 0⟩]
    ![⟨2, 6, 9, 9⟩]
    ![![975]]
    ![![89]]
    (by decide)

private lemma vanish_4_4 : Module.finrank ℂ (g4ComponentBideg 4 4) = 0 :=
  vanish_of_cert 2 ⟨4, by decide⟩ ⟨4, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 3, 0, 3, 0⟩, ⟨1, 0, 3, 0, 3, 0, 1, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩]
    ![![976, 715], ![696, 285]]
    ![![660, 256], ![300, 136]]
    (by decide)

private lemma vanish_4_6 : Module.finrank ℂ (g4ComponentBideg 4 6) = 0 :=
  vanish_of_cert 2 ⟨4, by decide⟩ ⟨6, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 3, 0, 5, 0⟩, ⟨1, 0, 1, 0, 3, 0, 4, 1⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩]
    ![![194, 557], ![646, 924]]
    ![![895, 167], ![748, 94]]
    (by decide)

private lemma vanish_4_8 : Module.finrank ℂ (g4ComponentBideg 4 8) = 0 :=
  vanish_of_cert 4 ⟨4, by decide⟩ ⟨8, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 3, 0, 7, 0⟩, ⟨1, 0, 1, 0, 3, 0, 6, 1⟩, ⟨1, 0, 1, 0, 3, 0, 5, 2⟩, ⟨0, 0, 3, 1, 4, 0, 4, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩, ⟨9, 8, 8, 4⟩, ⟨1, 2, 2, 5⟩]
    ![![965, 228, 638, 848], ![153, 737, 767, 288], ![522, 847, 788, 203], ![490, 585, 32, 916]]
    ![![607, 666, 469, 115], ![772, 788, 215, 282], ![728, 607, 22, 917], ![146, 939, 88, 699]]
    (by decide)

private lemma vanish_5_3 : Module.finrank ℂ (g4ComponentBideg 5 3) = 0 :=
  vanish_of_cert 2 ⟨5, by decide⟩ ⟨3, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 4, 0, 2, 0⟩, ⟨3, 0, 1, 0, 2, 0, 2, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩]
    ![![772, 280], ![617, 120]]
    ![![202, 874], ![189, 156]]
    (by decide)

private lemma vanish_5_5 : Module.finrank ℂ (g4ComponentBideg 5 5) = 0 :=
  vanish_of_cert 3 ⟨5, by decide⟩ ⟨5, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 4, 0, 4, 0⟩, ⟨1, 0, 1, 0, 4, 0, 3, 1⟩, ⟨0, 0, 3, 1, 5, 0, 1, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩, ⟨9, 8, 8, 4⟩]
    ![![844, 310, 1003], ![332, 223, 292], ![86, 145, 120]]
    ![![551, 645, 22], ![954, 997, 985], ![504, 309, 173]]
    (by decide)

private lemma vanish_5_7 : Module.finrank ℂ (g4ComponentBideg 5 7) = 0 :=
  vanish_of_cert 4 ⟨5, by decide⟩ ⟨7, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 4, 0, 6, 0⟩, ⟨1, 0, 1, 0, 4, 0, 5, 1⟩, ⟨0, 0, 3, 1, 5, 0, 3, 0⟩, ⟨1, 0, 3, 0, 4, 0, 4, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩, ⟨9, 8, 8, 4⟩, ⟨1, 2, 2, 5⟩]
    ![![279, 246, 683, 366], ![196, 252, 95, 735], ![845, 26, 407, 187], ![410, 326, 52, 898]]
    ![![180, 700, 545, 920], ![319, 56, 481, 15], ![686, 589, 903, 484], ![196, 808, 140, 442]]
    (by decide)

private lemma vanish_6_2 : Module.finrank ℂ (g4ComponentBideg 6 2) = 0 :=
  vanish_of_cert 2 ⟨6, by decide⟩ ⟨2, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 5, 0, 1, 0⟩, ⟨3, 0, 1, 0, 3, 0, 1, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩]
    ![![74, 784], ![135, 448]]
    ![![796, 625], ![634, 654]]
    (by decide)

private lemma vanish_6_4 : Module.finrank ℂ (g4ComponentBideg 6 4) = 0 :=
  vanish_of_cert 3 ⟨6, by decide⟩ ⟨4, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 5, 0, 3, 0⟩, ⟨1, 0, 1, 0, 4, 1, 3, 0⟩, ⟨1, 0, 3, 0, 5, 0, 1, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩, ⟨9, 8, 8, 4⟩]
    ![![117, 238, 239], ![117, 712, 207], ![978, 512, 195]]
    ![![669, 463, 334], ![814, 866, 189], ![44, 625, 214]]
    (by decide)

private lemma vanish_6_6 : Module.finrank ℂ (g4ComponentBideg 6 6) = 0 :=
  vanish_of_cert 4 ⟨6, by decide⟩ ⟨6, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 5, 0, 5, 0⟩, ⟨1, 0, 1, 0, 5, 0, 4, 1⟩, ⟨1, 0, 1, 0, 4, 1, 5, 0⟩, ⟨0, 0, 3, 1, 6, 0, 2, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩, ⟨9, 8, 8, 4⟩, ⟨1, 2, 2, 5⟩]
    ![![143, 932, 880, 868], ![418, 261, 469, 76], ![14, 671, 664, 680], ![163, 838, 787, 398]]
    ![![416, 936, 7, 484], ![295, 333, 1000, 287], ![579, 922, 937, 687], ![3, 525, 450, 1008]]
    (by decide)

private lemma vanish_6_8 : Module.finrank ℂ (g4ComponentBideg 6 8) = 0 :=
  vanish_of_cert 5 ⟨6, by decide⟩ ⟨8, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 5, 0, 7, 0⟩, ⟨1, 0, 1, 0, 5, 0, 6, 1⟩, ⟨1, 0, 1, 0, 5, 0, 5, 2⟩, ⟨1, 0, 1, 0, 4, 1, 6, 1⟩, ⟨0, 0, 3, 1, 6, 0, 4, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩, ⟨9, 8, 8, 4⟩, ⟨1, 2, 2, 5⟩, ⟨2, 8, 1, 8⟩]
    ![![781, 244, 330, 813, 732], ![14, 767, 359, 840, 356], ![161, 356, 672, 325, 542], ![136, 982, 72, 552, 944], ![321, 742, 797, 197, 759]]
    ![![204, 95, 133, 234, 613], ![648, 101, 48, 568, 254], ![782, 589, 610, 791, 181], ![745, 553, 514, 184, 185], ![862, 802, 875, 395, 496]]
    (by decide)

private lemma vanish_7_1 : Module.finrank ℂ (g4ComponentBideg 7 1) = 0 :=
  vanish_of_cert 1 ⟨7, by decide⟩ ⟨1, by decide⟩ rfl
    ![⟨4, 0, 0, 0, 3, 0, 1, 0⟩]
    ![⟨2, 6, 9, 9⟩]
    ![![211]]
    ![![373]]
    (by decide)

private lemma vanish_7_3 : Module.finrank ℂ (g4ComponentBideg 7 3) = 0 :=
  vanish_of_cert 2 ⟨7, by decide⟩ ⟨3, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 6, 0, 2, 0⟩, ⟨1, 0, 1, 0, 5, 1, 2, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩]
    ![![985, 996], ![984, 536]]
    ![![441, 182], ![350, 673]]
    (by decide)

private lemma vanish_7_5 : Module.finrank ℂ (g4ComponentBideg 7 5) = 0 :=
  vanish_of_cert 4 ⟨7, by decide⟩ ⟨5, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 6, 0, 4, 0⟩, ⟨1, 0, 1, 0, 6, 0, 3, 1⟩, ⟨1, 0, 1, 0, 5, 1, 4, 0⟩, ⟨0, 0, 3, 1, 7, 0, 1, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩, ⟨9, 8, 8, 4⟩, ⟨1, 2, 2, 5⟩]
    ![![417, 971, 292, 888], ![81, 793, 751, 132], ![922, 884, 878, 432], ![200, 368, 99, 96]]
    ![![449, 935, 250, 373], ![972, 951, 610, 704], ![618, 319, 781, 42], ![482, 16, 445, 65]]
    (by decide)

private lemma vanish_7_7 : Module.finrank ℂ (g4ComponentBideg 7 7) = 0 :=
  vanish_of_cert 5 ⟨7, by decide⟩ ⟨7, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 6, 0, 6, 0⟩, ⟨1, 0, 1, 0, 6, 0, 5, 1⟩, ⟨1, 0, 1, 0, 5, 1, 6, 0⟩, ⟨1, 0, 1, 0, 5, 1, 5, 1⟩, ⟨1, 0, 3, 0, 6, 0, 4, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩, ⟨9, 8, 8, 4⟩, ⟨1, 2, 2, 5⟩, ⟨2, 8, 1, 8⟩]
    ![![304, 436, 167, 1005, 496], ![373, 443, 883, 670, 192], ![1003, 202, 631, 453, 169], ![911, 58, 543, 330, 258], ![248, 943, 160, 821, 625]]
    ![![399, 51, 919, 806, 491], ![482, 372, 548, 174, 494], ![85, 152, 529, 510, 622], ![155, 870, 907, 311, 526], ![765, 216, 76, 677, 268]]
    (by decide)

private lemma vanish_8_2 : Module.finrank ℂ (g4ComponentBideg 8 2) = 0 :=
  vanish_of_cert 2 ⟨8, by decide⟩ ⟨2, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 7, 0, 1, 0⟩, ⟨3, 0, 1, 0, 5, 0, 1, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩]
    ![![571, 264], ![181, 118]]
    ![![599, 28], ![646, 872]]
    (by decide)

private lemma vanish_8_4 : Module.finrank ℂ (g4ComponentBideg 8 4) = 0 :=
  vanish_of_cert 4 ⟨8, by decide⟩ ⟨4, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 7, 0, 3, 0⟩, ⟨1, 0, 1, 0, 6, 1, 3, 0⟩, ⟨0, 0, 3, 1, 6, 2, 0, 0⟩, ⟨1, 0, 3, 0, 7, 0, 1, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩, ⟨9, 8, 8, 4⟩, ⟨1, 2, 2, 5⟩]
    ![![940, 555, 580, 433], ![613, 695, 387, 849], ![699, 956, 644, 935], ![538, 193, 287, 733]]
    ![![677, 645, 495, 603], ![143, 603, 983, 134], ![82, 208, 790, 330], ![134, 517, 825, 468]]
    (by decide)

private lemma vanish_8_6 : Module.finrank ℂ (g4ComponentBideg 8 6) = 0 :=
  vanish_of_cert 5 ⟨8, by decide⟩ ⟨6, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 7, 0, 5, 0⟩, ⟨1, 0, 1, 0, 7, 0, 4, 1⟩, ⟨1, 0, 1, 0, 6, 1, 5, 0⟩, ⟨1, 0, 1, 0, 6, 1, 4, 1⟩, ⟨0, 0, 3, 1, 8, 0, 2, 0⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩, ⟨9, 8, 8, 4⟩, ⟨1, 2, 2, 5⟩, ⟨2, 8, 1, 8⟩]
    ![![303, 392, 591, 965, 893], ![610, 31, 478, 202, 521], ![892, 957, 848, 707, 564], ![460, 887, 516, 610, 117], ![939, 21, 1006, 559, 82]]
    ![![58, 233, 345, 13, 320], ![313, 587, 221, 579, 421], ![587, 483, 536, 706, 389], ![575, 76, 890, 884, 626], ![833, 188, 675, 790, 428]]
    (by decide)

private lemma vanish_8_8 : Module.finrank ℂ (g4ComponentBideg 8 8) = 0 :=
  vanish_of_cert 7 ⟨8, by decide⟩ ⟨8, by decide⟩ rfl
    ![⟨1, 0, 1, 0, 7, 0, 7, 0⟩, ⟨1, 0, 1, 0, 7, 0, 6, 1⟩, ⟨1, 0, 1, 0, 7, 0, 5, 2⟩, ⟨1, 0, 1, 0, 6, 1, 7, 0⟩, ⟨1, 0, 1, 0, 6, 1, 6, 1⟩, ⟨0, 0, 3, 1, 8, 0, 4, 0⟩, ⟨0, 0, 3, 1, 8, 0, 3, 1⟩]
    ![⟨2, 6, 9, 9⟩, ⟨2, 4, 9, 7⟩, ⟨9, 8, 8, 4⟩, ⟨1, 2, 2, 5⟩, ⟨2, 8, 1, 8⟩, ⟨6, 4, 7, 5⟩, ⟨6, 6, 7, 9⟩]
    ![![759, 965, 165, 1004, 560, 528, 548], ![921, 296, 899, 58, 592, 544, 602], ![596, 461, 384, 247, 132, 25, 865], ![332, 265, 436, 870, 437, 934, 282], ![949, 929, 50, 966, 897, 104, 424], ![96, 242, 570, 307, 652, 702, 590], ![896, 698, 6, 927, 37, 594, 0]]
    ![![750, 946, 59, 686, 456, 293, 250], ![489, 454, 401, 412, 998, 298, 15], ![30, 128, 323, 151, 903, 434, 665], ![638, 974, 64, 588, 964, 178, 856], ![691, 918, 623, 673, 145, 990, 962], ![987, 300, 492, 936, 590, 403, 287], ![833, 791, 577, 379, 102, 746, 197]]
    (by decide)

/-! ### Zero-`dMult` bidegrees and the 6 witness bidegrees -/

private lemma zero_of_dMult_zero (a b : Fin 9) (h0 : dMult a.1 b.1 = 0) :
    Module.finrank ℂ (g4ComponentBideg a.1 b.1) = 0 := by
  have hle := finrank_g4ComponentBideg_le_DBideg a.1 b.1
  rw [dim_DBideg a b, h0] at hle
  omega

private lemma witness_finrank_eq_one (k : Fin 6) (a b : ℕ)
    (hab : (![(0, 4), (2, 2), (2, 4), (3, 1), (5, 1), (8, 0)] : Fin 6 → ℕ × ℕ) k = (a, b)) :
    Module.finrank ℂ (g4ComponentBideg a b) = 1 := by
  let degs : Fin 6 → ℕ × ℕ := ![(0, 4), (2, 2), (2, 4), (3, 1), (5, 1), (8, 0)]
  have hda : (degs k).1 = a := congrArg Prod.fst hab
  have hdb : (degs k).2 = b := congrArg Prod.snd hab
  rw [← hda, ← hdb]
  obtain ⟨v, L, hdeg, heig, hval, hann⟩ := sep_bideg zeta zeta_root
  have hvD : v k ∈ DBideg (degs k).1 (degs k).2 :=
    mem_DBideg.mpr ⟨hdeg k, (heig k).1, (heig k).2⟩
  have hq_mem : quotientMap zeta (v k) ∈ g4ComponentBideg (degs k).1 (degs k).2 := by
    rw [g4ComponentBideg_eq_map_DBideg]
    exact ⟨v k, hvD, rfl⟩
  have hq_ne : quotientMap zeta (v k) ≠ 0 := by
    intro h0
    have hmemI : v k ∈ hilbertIdeal zeta := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hL0 : ∀ p ∈ hilbertIdeal zeta, ∀ r : P, L k (r * p) = 0 := by
      intro p hp
      change p ∈ Submodule.span P {q | positive zeta q} at hp
      induction hp using Submodule.span_induction with
      | mem q hq => intro r; exact hann k r q hq
      | zero => intro r; simp
      | add x y _ _ hx hy => intro r; rw [mul_add, map_add, hx r, hy r, add_zero]
      | smul a x _ hx => intro r; rw [smul_eq_mul, ← mul_assoc]; exact hx (r * a)
    have hzero := hL0 (v k) hmemI 1
    rw [one_mul, hval k] at hzero
    exact one_ne_zero hzero
  have hpos : 0 < Module.finrank ℂ (g4ComponentBideg (degs k).1 (degs k).2) := by
    have := finiteDR zeta zeta_root
    have : Module.Finite ℂ (g4ComponentBideg (degs k).1 (degs k).2) :=
      Module.Finite.of_injective (g4ComponentBideg (degs k).1 (degs k).2).subtype
        Subtype.val_injective
    have hne : Nontrivial (g4ComponentBideg (degs k).1 (degs k).2) :=
      ⟨⟨⟨quotientMap zeta (v k), hq_mem⟩, 0, fun h => hq_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hle : Module.finrank ℂ (g4ComponentBideg (degs k).1 (degs k).2) ≤ 1 := by
    have h1 := finrank_g4ComponentBideg_le_DBideg (degs k).1 (degs k).2
    have hdim : Module.finrank ℂ (DBideg (degs k).1 (degs k).2) = 1 := by
      fin_cases k
      · exact dim_DBideg ⟨0, by decide⟩ ⟨4, by decide⟩
      · exact dim_DBideg ⟨2, by decide⟩ ⟨2, by decide⟩
      · exact dim_DBideg ⟨2, by decide⟩ ⟨4, by decide⟩
      · exact dim_DBideg ⟨3, by decide⟩ ⟨1, by decide⟩
      · exact dim_DBideg ⟨5, by decide⟩ ⟨1, by decide⟩
      · exact dim_DBideg ⟨8, by decide⟩ ⟨0, by decide⟩
    omega
  omega

private lemma finrank_eq_ite_zero {a b : ℕ}
    (h0 : Module.finrank ℂ (g4ComponentBideg a b) = 0)
    (hnot : (a, b) ∉ witnessBidegrees) :
    Module.finrank ℂ (g4ComponentBideg a b) = if (a, b) ∈ witnessBidegrees then 1 else 0 := by
  rw [h0, ite_eq_right_iff.mpr fun h => (hnot h).elim]

private lemma finrank_eq_ite_one {a b : ℕ}
    (h1 : Module.finrank ℂ (g4ComponentBideg a b) = 1)
    (hmem : (a, b) ∈ witnessBidegrees) :
    Module.finrank ℂ (g4ComponentBideg a b) = if (a, b) ∈ witnessBidegrees then 1 else 0 := by
  rw [h1, ite_eq_left_iff.mpr fun h => (h hmem).elim]

private lemma prop_g4_row0 (b : Fin 9) :
    Module.finrank ℂ (g4ComponentBideg 0 b.1) =
      if (0, b.1) ∈ witnessBidegrees then 1 else 0 := by
  fin_cases b
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨0, by decide⟩ ⟨0, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨0, by decide⟩ ⟨1, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨0, by decide⟩ ⟨2, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨0, by decide⟩ ⟨3, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_one (witness_finrank_eq_one ⟨0, by decide⟩ 0 4 (by decide)) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨0, by decide⟩ ⟨5, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨0, by decide⟩ ⟨6, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨0, by decide⟩ ⟨7, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_0_8 (by decide)

private lemma prop_g4_row1 (b : Fin 9) :
    Module.finrank ℂ (g4ComponentBideg 1 b.1) =
      if (1, b.1) ∈ witnessBidegrees then 1 else 0 := by
  fin_cases b
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨1, by decide⟩ ⟨0, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨1, by decide⟩ ⟨1, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨1, by decide⟩ ⟨2, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨1, by decide⟩ ⟨3, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨1, by decide⟩ ⟨4, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_1_5 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨1, by decide⟩ ⟨6, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_1_7 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨1, by decide⟩ ⟨8, by decide⟩ rfl) (by decide)

private lemma prop_g4_row2 (b : Fin 9) :
    Module.finrank ℂ (g4ComponentBideg 2 b.1) =
      if (2, b.1) ∈ witnessBidegrees then 1 else 0 := by
  fin_cases b
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨2, by decide⟩ ⟨0, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨2, by decide⟩ ⟨1, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_one (witness_finrank_eq_one ⟨1, by decide⟩ 2 2 (by decide)) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨2, by decide⟩ ⟨3, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_one (witness_finrank_eq_one ⟨2, by decide⟩ 2 4 (by decide)) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨2, by decide⟩ ⟨5, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_2_6 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨2, by decide⟩ ⟨7, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_2_8 (by decide)

private lemma prop_g4_row3 (b : Fin 9) :
    Module.finrank ℂ (g4ComponentBideg 3 b.1) =
      if (3, b.1) ∈ witnessBidegrees then 1 else 0 := by
  fin_cases b
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨3, by decide⟩ ⟨0, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_one (witness_finrank_eq_one ⟨3, by decide⟩ 3 1 (by decide)) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨3, by decide⟩ ⟨2, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_3_3 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨3, by decide⟩ ⟨4, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_3_5 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨3, by decide⟩ ⟨6, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_3_7 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨3, by decide⟩ ⟨8, by decide⟩ rfl) (by decide)

private lemma prop_g4_row4 (b : Fin 9) :
    Module.finrank ℂ (g4ComponentBideg 4 b.1) =
      if (4, b.1) ∈ witnessBidegrees then 1 else 0 := by
  fin_cases b
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨4, by decide⟩ ⟨0, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨4, by decide⟩ ⟨1, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_4_2 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨4, by decide⟩ ⟨3, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_4_4 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨4, by decide⟩ ⟨5, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_4_6 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨4, by decide⟩ ⟨7, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_4_8 (by decide)

private lemma prop_g4_row5 (b : Fin 9) :
    Module.finrank ℂ (g4ComponentBideg 5 b.1) =
      if (5, b.1) ∈ witnessBidegrees then 1 else 0 := by
  fin_cases b
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨5, by decide⟩ ⟨0, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_one (witness_finrank_eq_one ⟨4, by decide⟩ 5 1 (by decide)) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨5, by decide⟩ ⟨2, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_5_3 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨5, by decide⟩ ⟨4, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_5_5 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨5, by decide⟩ ⟨6, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_5_7 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨5, by decide⟩ ⟨8, by decide⟩ rfl) (by decide)

private lemma prop_g4_row6 (b : Fin 9) :
    Module.finrank ℂ (g4ComponentBideg 6 b.1) =
      if (6, b.1) ∈ witnessBidegrees then 1 else 0 := by
  fin_cases b
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨6, by decide⟩ ⟨0, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨6, by decide⟩ ⟨1, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_6_2 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨6, by decide⟩ ⟨3, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_6_4 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨6, by decide⟩ ⟨5, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_6_6 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨6, by decide⟩ ⟨7, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_6_8 (by decide)

private lemma prop_g4_row7 (b : Fin 9) :
    Module.finrank ℂ (g4ComponentBideg 7 b.1) =
      if (7, b.1) ∈ witnessBidegrees then 1 else 0 := by
  fin_cases b
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨7, by decide⟩ ⟨0, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_7_1 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨7, by decide⟩ ⟨2, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_7_3 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨7, by decide⟩ ⟨4, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_7_5 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨7, by decide⟩ ⟨6, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_7_7 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨7, by decide⟩ ⟨8, by decide⟩ rfl) (by decide)

private lemma prop_g4_row8 (b : Fin 9) :
    Module.finrank ℂ (g4ComponentBideg 8 b.1) =
      if (8, b.1) ∈ witnessBidegrees then 1 else 0 := by
  fin_cases b
  · exact finrank_eq_ite_one (witness_finrank_eq_one ⟨5, by decide⟩ 8 0 (by decide)) (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨8, by decide⟩ ⟨1, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_8_2 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨8, by decide⟩ ⟨3, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_8_4 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨8, by decide⟩ ⟨5, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_8_6 (by decide)
  · exact finrank_eq_ite_zero (zero_of_dMult_zero ⟨8, by decide⟩ ⟨7, by decide⟩ rfl) (by decide)
  · exact finrank_eq_ite_zero vanish_8_8 (by decide)

private lemma prop_g4_fin9 (a b : Fin 9) :
    Module.finrank ℂ (g4ComponentBideg a.1 b.1) =
      if (a.1, b.1) ∈ witnessBidegrees then 1 else 0 := by
  fin_cases a
  · exact prop_g4_row0 b
  · exact prop_g4_row1 b
  · exact prop_g4_row2 b
  · exact prop_g4_row3 b
  · exact prop_g4_row4 b
  · exact prop_g4_row5 b
  · exact prop_g4_row6 b
  · exact prop_g4_row7 b
  · exact prop_g4_row8 b

/-- Proposition (`prop:g4`): exact bidegree multiplicities of `M^(1)(G₄)` for all `(a, b) ∈ ℕ²`. -/
theorem prop_g4 (a b : ℕ) :
    Module.finrank ℂ (g4ComponentBideg a b) =
      if (a, b) ∈ witnessBidegrees then 1 else 0 := by
  by_cases ha : a < 9
  · by_cases hb : b < 9
    · exact prop_g4_fin9 ⟨a, ha⟩ ⟨b, hb⟩
    · have hb9 : 9 ≤ b := by omega
      rw [finrank_g4ComponentBideg_eq_zero_of_cutoff (Or.inr hb9)]
      have hnot : (a, b) ∉ witnessBidegrees := by
        simp only [witnessBidegrees, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      rw [ite_eq_right_iff.mpr fun h => (hnot h).elim]
  · have ha9 : 9 ≤ a := by omega
    rw [finrank_g4ComponentBideg_eq_zero_of_cutoff (Or.inl ha9)]
    have hnot : (a, b) ∉ witnessBidegrees := by
      simp only [witnessBidegrees, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [ite_eq_right_iff.mpr fun h => (hnot h).elim]

#print axioms prop_g4
end Stump
