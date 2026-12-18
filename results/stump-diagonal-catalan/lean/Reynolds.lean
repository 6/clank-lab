import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Operations

/-!
# Reynolds reduction of the determinantal component (`lem:reynolds`)

For a finite subgroup `W ⊆ GL(V)` acting diagonally on `S = Sym(V* ⊕ V)` over `ℂ`
(inverse-transpose on `V*`, natural on `V`), this module proves both parts of
Lemma `lem:reynolds`:

* `Stump.reynolds_m1` (`lem:reynolds(i)`): as bigraded `W`-modules,
  `M^(1)(W) = e_ε(S / I) ≅ D / B_+ D`.
* `Stump.reynolds_m2` (`lem:reynolds(ii)`): when `(det g)^2 = 1` for all `g ∈ W`
  (as for any finite real reflection group), as bigraded `W`-modules,
  `M^(2)(W) = e_ε((A / A I) ⊗ ε) ≅ (D^2 / B_+ D^2) ⊗ ε`.
-/

noncomputable section
namespace Stump

open MvPolynomial Matrix
open scoped BigOperators

/-- Polynomial ring `S = Sym(V* ⊕ V)` for `V = ℂ^ℓ`.
`Sum.inl i` are the `x`-variables (`V*`), `Sum.inr j` are the `y`-variables (`V`). -/
abbrev SymBi (ℓ : ℕ) := MvPolynomial (Fin ℓ ⊕ Fin ℓ) ℂ

/-- The `x`-degree (`V*`-degree) of a monomial. -/
def xDegBi {ℓ : ℕ} (m : (Fin ℓ ⊕ Fin ℓ) →₀ ℕ) : ℕ :=
  ∑ i : Fin ℓ, m (Sum.inl i)

/-- The `y`-degree (`V`-degree) of a monomial. -/
def yDegBi {ℓ : ℕ} (m : (Fin ℓ ⊕ Fin ℓ) →₀ ℕ) : ℕ :=
  ∑ j : Fin ℓ, m (Sum.inr j)

lemma xDegBi_zero {ℓ : ℕ} : xDegBi (0 : (Fin ℓ ⊕ Fin ℓ) →₀ ℕ) = 0 := by
  simp [xDegBi]

lemma yDegBi_zero {ℓ : ℕ} : yDegBi (0 : (Fin ℓ ⊕ Fin ℓ) →₀ ℕ) = 0 := by
  simp [yDegBi]

lemma xDegBi_add {ℓ : ℕ} (m n : (Fin ℓ ⊕ Fin ℓ) →₀ ℕ) :
    xDegBi (m + n) = xDegBi m + xDegBi n := by
  simp [xDegBi, Finset.sum_add_distrib]

lemma yDegBi_add {ℓ : ℕ} (m n : (Fin ℓ ⊕ Fin ℓ) →₀ ℕ) :
    yDegBi (m + n) = yDegBi m + yDegBi n := by
  simp [yDegBi, Finset.sum_add_distrib]

/-- Bidegree `(a, b)` subspace `S_{a,b} ⊆ Sym(V* ⊕ V)`. -/
def bidegBi (ℓ a b : ℕ) : Submodule ℂ (SymBi ℓ) where
  carrier := {p | ∀ m ∈ p.support, xDegBi m = a ∧ yDegBi m = b}
  add_mem' {p q} hp hq m hm := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  zero_mem' m hm := by simp at hm
  smul_mem' c {p} hp m hm := hp m (MvPolynomial.support_smul hm)

lemma C_mem_bidegBi {ℓ : ℕ} (c : ℂ) : (C c : SymBi ℓ) ∈ bidegBi ℓ 0 0 := by
  intro m hm
  have h0 : m = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    simp [Ne.symm hne] at hm
  subst h0
  exact ⟨xDegBi_zero, yDegBi_zero⟩

lemma X_inl_mem_bidegBi {ℓ : ℕ} (i : Fin ℓ) :
    (X (Sum.inl i) : SymBi ℓ) ∈ bidegBi ℓ 1 0 := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [xDegBi, yDegBi, Finsupp.single_apply]

lemma X_inr_mem_bidegBi {ℓ : ℕ} (j : Fin ℓ) :
    (X (Sum.inr j) : SymBi ℓ) ∈ bidegBi ℓ 0 1 := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [xDegBi, yDegBi, Finsupp.single_apply]

lemma mul_mem_bidegBi {ℓ a₁ b₁ a₂ b₂ : ℕ} {p q : SymBi ℓ}
    (hp : p ∈ bidegBi ℓ a₁ b₁) (hq : q ∈ bidegBi ℓ a₂ b₂) :
    p * q ∈ bidegBi ℓ (a₁ + a₂) (b₁ + b₂) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨⟨u, v⟩, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hu : u ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hv : v ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hadd : u + v = m := Finset.mem_antidiagonal.mp huv
  subst hadd
  exact ⟨by rw [xDegBi_add, (hp u hu).1, (hq v hv).1],
         by rw [yDegBi_add, (hp u hu).2, (hq v hv).2]⟩

lemma pow_mem_bidegBi {ℓ a b : ℕ} {p : SymBi ℓ} (hp : p ∈ bidegBi ℓ a b) (k : ℕ) :
    p ^ k ∈ bidegBi ℓ (k * a) (k * b) := by
  induction k with
  | zero => simpa using C_mem_bidegBi (ℓ := ℓ) 1
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact mul_mem_bidegBi ih hp

/-- Diagonal left action of `GL(ℓ, ℂ)` on `Sym(V* ⊕ V)`:
`g` acts by `g⁻¹ᵀ` on `x` (`V*`) and by `g` on `y` (`V`). -/
def diagAct {ℓ : ℕ} (g : GeneralLinearGroup (Fin ℓ) ℂ) : SymBi ℓ →ₐ[ℂ] SymBi ℓ :=
  aeval (fun v => match v with
    | Sum.inl i => ∑ k : Fin ℓ, C (((g⁻¹ : GeneralLinearGroup (Fin ℓ) ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ) i k) * X (Sum.inl k)
    | Sum.inr j => ∑ k : Fin ℓ, C ((g : Matrix (Fin ℓ) (Fin ℓ) ℂ) k j) * X (Sum.inr k))

lemma diagAct_one {ℓ : ℕ} : diagAct (1 : GeneralLinearGroup (Fin ℓ) ℂ) = AlgHom.id ℂ (SymBi ℓ) := by
  apply MvPolynomial.algHom_ext
  rintro (i | j)
  · simp [diagAct, Matrix.one_apply, eq_comm]
  · simp [diagAct, Matrix.one_apply]

lemma diagAct_mul {ℓ : ℕ} (g h : GeneralLinearGroup (Fin ℓ) ℂ) :
    diagAct (g * h) = (diagAct g).comp (diagAct h) := by
  apply MvPolynomial.algHom_ext
  rintro (i | j)
  · simp only [diagAct, AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C,
      algebraMap_eq]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    simp [_root_.mul_inv_rev, Matrix.mul_apply]
  · simp only [diagAct, AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C,
      algebraMap_eq]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => mul_comm _ _

lemma diagAct_X_inl_mem_bideg {ℓ : ℕ} (g : GeneralLinearGroup (Fin ℓ) ℂ) (i : Fin ℓ) :
    diagAct g (X (Sum.inl i)) ∈ bidegBi ℓ 1 0 := by
  simp only [diagAct, aeval_X]
  refine Submodule.sum_mem _ fun k _ => ?_
  simpa only [← smul_eq_C_mul] using Submodule.smul_mem _ _ (X_inl_mem_bidegBi k)

lemma diagAct_X_inr_mem_bideg {ℓ : ℕ} (g : GeneralLinearGroup (Fin ℓ) ℂ) (j : Fin ℓ) :
    diagAct g (X (Sum.inr j)) ∈ bidegBi ℓ 0 1 := by
  simp only [diagAct, aeval_X]
  refine Submodule.sum_mem _ fun k _ => ?_
  simpa only [← smul_eq_C_mul] using Submodule.smul_mem _ _ (X_inr_mem_bidegBi k)

lemma diagAct_monomial_mem_bideg {ℓ : ℕ} (g : GeneralLinearGroup (Fin ℓ) ℂ)
    (m : (Fin ℓ ⊕ Fin ℓ) →₀ ℕ) (c : ℂ) :
    diagAct g (monomial m c) ∈ bidegBi ℓ (xDegBi m) (yDegBi m) := by
  rw [monomial_eq, map_mul]
  have hC : diagAct g (C c) = C c := by simp [diagAct]
  rw [hC, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [Finsupp.prod, map_prod]
  have hprod : ∀ (s : Finset (Fin ℓ ⊕ Fin ℓ)),
      (∏ v ∈ s, diagAct g (X v) ^ m v) ∈
        bidegBi ℓ (∑ v ∈ s, match v with | Sum.inl _ => m v | Sum.inr _ => 0)
                  (∑ v ∈ s, match v with | Sum.inl _ => 0 | Sum.inr _ => m v) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using C_mem_bidegBi (ℓ := ℓ) 1
    | insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.sum_insert hv, Finset.sum_insert hv]
      cases v with
      | inl i =>
        have h1 : diagAct g (X (Sum.inl i)) ^ m (Sum.inl i) ∈ bidegBi ℓ (m (Sum.inl i)) 0 := by
          simpa using pow_mem_bidegBi (diagAct_X_inl_mem_bideg g i) (m (Sum.inl i))
        simpa using mul_mem_bidegBi h1 ih
      | inr j =>
        have h1 : diagAct g (X (Sum.inr j)) ^ m (Sum.inr j) ∈ bidegBi ℓ 0 (m (Sum.inr j)) := by
          simpa using pow_mem_bidegBi (diagAct_X_inr_mem_bideg g j) (m (Sum.inr j))
        simpa using mul_mem_bidegBi h1 ih
  have hx : (∑ v ∈ m.support, match v with | Sum.inl _ => m v | Sum.inr _ => 0) = xDegBi m := by
    rw [xDegBi, Finset.sum_subset (Finset.subset_univ m.support)]
    · rw [Fintype.sum_sum_type]; simp
    · intro v _ hv
      have : m v = 0 := Finsupp.notMem_support_iff.mp hv
      cases v <;> simp [this]
  have hy : (∑ v ∈ m.support, match v with | Sum.inl _ => 0 | Sum.inr _ => m v) = yDegBi m := by
    rw [yDegBi, Finset.sum_subset (Finset.subset_univ m.support)]
    · rw [Fintype.sum_sum_type]; simp
    · intro v _ hv
      have : m v = 0 := Finsupp.notMem_support_iff.mp hv
      cases v <;> simp [this]
  have hp := hprod m.support
  simp only [map_pow] at hp ⊢
  rwa [hx, hy] at hp

lemma diagAct_mem_bideg {ℓ a b : ℕ} (g : GeneralLinearGroup (Fin ℓ) ℂ)
    {p : SymBi ℓ} (hp : p ∈ bidegBi ℓ a b) : diagAct g p ∈ bidegBi ℓ a b := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have ⟨hx, hy⟩ := hp m hm
  rw [← hx, ← hy]
  exact diagAct_monomial_mem_bideg g m (p.coeff m)

/-! ### Invariants, ideals, and Reynolds projectors for finite `W ⊆ GL(ℓ, ℂ)` -/

section FiniteGroup

variable {ℓ : ℕ} (W : Subgroup (GeneralLinearGroup (Fin ℓ) ℂ))

/-- Invariant subalgebra `B = S^W`. -/
def invSubalg : Subalgebra ℂ (SymBi ℓ) where
  carrier := {p | ∀ g : W, diagAct g.1 p = p}
  mul_mem' {p q} hp hq g := by rw [map_mul, hp g, hq g]
  one_mem' g := map_one _
  add_mem' {p q} hp hq g := by rw [map_add, hp g, hq g]
  zero_mem' g := map_zero _
  algebraMap_mem' c g := AlgHom.commutes _ c

/-- Positive-degree invariants `B_+ = ⊕_{a+b>0} B_{a,b} = {f ∈ B | constantCoeff f = 0}`. -/
def posInv : Submodule ℂ (SymBi ℓ) where
  carrier := {p | p ∈ invSubalg W ∧ constantCoeff p = 0}
  add_mem' {p q} hp hq := ⟨(invSubalg W).add_mem hp.1 hq.1, by rw [map_add, hp.2, hq.2, add_zero]⟩
  zero_mem' := ⟨(invSubalg W).zero_mem, map_zero _⟩
  smul_mem' c {p} hp := ⟨(invSubalg W).smul_mem hp.1 c, by rw [smul_eq_C_mul, map_mul, hp.2, mul_zero]⟩

/-- The Hilbert ideal `I = S B_+`. -/
def hilbertIdealW : Ideal (SymBi ℓ) := Ideal.span (posInv W : Set (SymBi ℓ))

lemma hilbertIdealW_stable (g : W) {p : SymBi ℓ} (hp : p ∈ hilbertIdealW W) :
    diagAct g.1 p ∈ hilbertIdealW W := by
  change p ∈ Submodule.span (SymBi ℓ) (posInv W : Set (SymBi ℓ)) at hp
  induction hp using Submodule.span_induction with
  | mem f hf =>
    rw [hf.1 g]
    exact Ideal.subset_span hf
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul r _ _ hb => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb

/-- The determinant character `ε(g) = det(g)`. -/
def eps (g : W) : ℂ := Matrix.det (g.1 : Matrix (Fin ℓ) (Fin ℓ) ℂ)

lemma eps_ne_zero (g : W) : eps W g ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit).ne_zero

lemma eps_mul (g h : W) : eps W (g * h) = eps W g * eps W h := by
  simp [eps, Matrix.det_mul]

section WithFintype

variable [Fintype W]

/-- Trivial Reynolds projector `e = (1/|W|) ∑_{g ∈ W} g` on `S`. -/
def reynoldsTriv : SymBi ℓ →ₗ[ℂ] SymBi ℓ :=
  (Fintype.card W : ℂ)⁻¹ • ∑ g : W, (diagAct g.1).toLinearMap

/-- Determinantal Reynolds projector `e_ε = (1/|W|) ∑_{g ∈ W} det(g)⁻¹ g` on `S`. -/
def reynoldsDet : SymBi ℓ →ₗ[ℂ] SymBi ℓ :=
  (Fintype.card W : ℂ)⁻¹ • ∑ g : W, (eps W g)⁻¹ • (diagAct g.1).toLinearMap

lemma reynoldsTriv_apply (p : SymBi ℓ) :
    reynoldsTriv W p = (Fintype.card W : ℂ)⁻¹ • ∑ g : W, diagAct g.1 p := by
  simp [reynoldsTriv, LinearMap.sum_apply]

lemma reynoldsDet_apply (p : SymBi ℓ) :
    reynoldsDet W p = (Fintype.card W : ℂ)⁻¹ • ∑ g : W, (eps W g)⁻¹ • diagAct g.1 p := by
  simp [reynoldsDet, LinearMap.sum_apply]

lemma card_ne_zero : (Fintype.card W : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨1⟩))

lemma reynoldsTriv_mem_bideg {a b : ℕ} {p : SymBi ℓ} (hp : p ∈ bidegBi ℓ a b) :
    reynoldsTriv W p ∈ bidegBi ℓ a b := by
  rw [reynoldsTriv_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => diagAct_mem_bideg g.1 hp)

lemma reynoldsDet_mem_bideg {a b : ℕ} {p : SymBi ℓ} (hp : p ∈ bidegBi ℓ a b) :
    reynoldsDet W p ∈ bidegBi ℓ a b := by
  rw [reynoldsDet_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ =>
    Submodule.smul_mem _ _ (diagAct_mem_bideg g.1 hp))

lemma diagAct_reynoldsTriv (g : W) (p : SymBi ℓ) :
    diagAct g.1 (reynoldsTriv W p) = reynoldsTriv W p := by
  rw [reynoldsTriv_apply, map_smul, map_sum]
  refine congrArg ((Fintype.card W : ℂ)⁻¹ • ·) ?_
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro a
  change diagAct g.1 (diagAct a.1 p) = diagAct (g * a).1 p
  rw [Subgroup.coe_mul, diagAct_mul, AlgHom.comp_apply]

lemma diagAct_reynoldsDet (g : W) (p : SymBi ℓ) :
    diagAct g.1 (reynoldsDet W p) = eps W g • reynoldsDet W p := by
  rw [reynoldsDet_apply, map_smul, map_sum, smul_comm (eps W g)]
  refine congrArg ((Fintype.card W : ℂ)⁻¹ • ·) ?_
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro a
  change diagAct g.1 ((eps W a)⁻¹ • diagAct a.1 p) =
    eps W g • ((eps W (g * a))⁻¹ • diagAct (g * a).1 p)
  rw [map_smul, Subgroup.coe_mul, diagAct_mul, AlgHom.comp_apply, eps_mul, mul_inv,
    smul_smul, ← mul_assoc, mul_inv_cancel₀ (eps_ne_zero W g), one_mul]

lemma reynoldsTriv_eq_self {p : SymBi ℓ} (hp : p ∈ invSubalg W) :
    reynoldsTriv W p = p := by
  rw [reynoldsTriv_apply]
  have hterm : ∀ g : W, diagAct g.1 p = p := hp
  simp only [hterm, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (card_ne_zero W)]

lemma reynoldsDet_eq_self {p : SymBi ℓ} (hp : ∀ g : W, diagAct g.1 p = eps W g • p) :
    reynoldsDet W p = p := by
  rw [reynoldsDet_apply]
  have hterm : ∀ g : W, (eps W g)⁻¹ • diagAct g.1 p = p := fun g => by
    rw [hp g, inv_smul_smul₀ (eps_ne_zero W g)]
  simp only [hterm, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (card_ne_zero W)]

lemma reynoldsTriv_mul_inv (p : SymBi ℓ) {f : SymBi ℓ} (hf : f ∈ invSubalg W) :
    reynoldsTriv W (p * f) = reynoldsTriv W p * f := by
  rw [reynoldsTriv_apply, reynoldsTriv_apply, smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul, hf g]

lemma reynoldsDet_mul_inv (p : SymBi ℓ) {f : SymBi ℓ} (hf : f ∈ invSubalg W) :
    reynoldsDet W (p * f) = reynoldsDet W p * f := by
  rw [reynoldsDet_apply, reynoldsDet_apply, smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul, hf g, smul_mul_assoc]

/-- The determinantal submodule `D = e_ε S ⊆ S`. -/
def detSubmod : Submodule ℂ (SymBi ℓ) := LinearMap.range (reynoldsDet W)

lemma mem_detSubmod_iff {p : SymBi ℓ} :
    p ∈ detSubmod W ↔ ∀ g : W, diagAct g.1 p = eps W g • p := by
  constructor
  · rintro ⟨q, rfl⟩ g
    exact diagAct_reynoldsDet W g q
  · intro hp
    exact ⟨p, reynoldsDet_eq_self W hp⟩

/-- The submodule `B_+ D ⊆ D`. -/
def BplusD : Submodule ℂ (detSubmod W) :=
  Submodule.span ℂ {x : detSubmod W | ∃ f ∈ posInv W, ∃ d : detSubmod W, x.1 = f * d.1}

/-! ### Part (i): `M^(1)(W) = e_ε(S / I) ≅ D / B_+ D` -/

/-- The diagonal coinvariant ring `DR^(1)(W) = S / I`. -/
abbrev DR1 := SymBi ℓ ⧸ hilbertIdealW W

/-- Quotient projection `S →ₐ[ℂ] DR^(1)(W)`. -/
def mkDR1 : SymBi ℓ →ₐ[ℂ] DR1 W := Ideal.Quotient.mkₐ ℂ (hilbertIdealW W)

/-- Action of `g ∈ W` on `DR^(1)(W)`. -/
def actDR1 (g : W) : DR1 W →ₐ[ℂ] DR1 W :=
  Ideal.Quotient.liftₐ (hilbertIdealW W) ((mkDR1 W).comp (diagAct g.1)) fun p hp => by
    change Ideal.Quotient.mk (hilbertIdealW W) (diagAct g.1 p) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hilbertIdealW_stable W g hp)

/-- Determinantal projector `e_ε` on `DR^(1)(W)`. -/
def eDetDR1 : DR1 W →ₗ[ℂ] DR1 W :=
  (Fintype.card W : ℂ)⁻¹ • ∑ g : W, (eps W g)⁻¹ • (actDR1 W g).toLinearMap

lemma eDetDR1_mk (p : SymBi ℓ) :
    eDetDR1 W (mkDR1 W p) = mkDR1 W (reynoldsDet W p) := by
  simp only [eDetDR1, reynoldsDet_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply, map_smul, map_sum]
  rfl

/-- `M^(1)(W) = e_ε DR^(1)(W)`. -/
def M1 : Submodule ℂ (DR1 W) := LinearMap.range (eDetDR1 W)

lemma actDR1_eDetDR1 (g : W) (y : DR1 W) :
    actDR1 W g (eDetDR1 W y) = eps W g • eDetDR1 W y := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  change actDR1 W g (eDetDR1 W (mkDR1 W p)) = eps W g • eDetDR1 W (mkDR1 W p)
  rw [eDetDR1_mk]
  change mkDR1 W (diagAct g.1 (reynoldsDet W p)) = eps W g • mkDR1 W (reynoldsDet W p)
  rw [diagAct_reynoldsDet, map_smul]

/-- `W`-action on `M^(1)(W)`. -/
def actM1 (g : W) : M1 W →ₗ[ℂ] M1 W where
  toFun x := ⟨actDR1 W g x.1, by
    rcases x.2 with ⟨y, hy⟩
    refine ⟨eps W g • y, ?_⟩
    rw [map_smul, hy, ← hy, actDR1_eDetDR1]⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

/-- `W`-action on `D`. -/
def actDetSubmod (g : W) : detSubmod W →ₗ[ℂ] detSubmod W where
  toFun d := ⟨diagAct g.1 d.1, by
    rw [(mem_detSubmod_iff W).mp d.2 g]
    exact Submodule.smul_mem _ _ d.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

lemma BplusD_stable (g : W) {x : detSubmod W} (hx : x ∈ BplusD W) :
    actDetSubmod W g x ∈ BplusD W := by
  have heq : actDetSubmod W g x = eps W g • x := by
    apply Subtype.ext
    exact (mem_detSubmod_iff W).mp x.2 g
  rw [heq]
  exact Submodule.smul_mem _ _ hx

/-- `W`-action on `D / B_+ D`. -/
def actQuotD (g : W) : (detSubmod W ⧸ BplusD W) →ₗ[ℂ] (detSubmod W ⧸ BplusD W) :=
  Submodule.mapQ (BplusD W) (BplusD W) (actDetSubmod W g) fun _ hx => BplusD_stable W g hx

/-- Bidegree `(a, b)` subspace of `M^(1)(W)`. -/
def M1Bideg (a b : ℕ) : Submodule ℂ (M1 W) :=
  ((bidegBi ℓ a b).map (mkDR1 W).toLinearMap).comap (M1 W).subtype

/-- Bidegree `(a, b)` subspace of `D / B_+ D`. -/
def quotDBideg (a b : ℕ) : Submodule ℂ (detSubmod W ⧸ BplusD W) :=
  ((bidegBi ℓ a b).comap (detSubmod W).subtype).map (BplusD W).mkQ

/-- Canonical surjection `D →ₗ[ℂ] M^(1)(W)`. -/
def mapDToM1 : detSubmod W →ₗ[ℂ] M1 W where
  toFun d := ⟨mkDR1 W d.1, ⟨mkDR1 W d.1, by
    rw [eDetDR1_mk, reynoldsDet_eq_self W ((mem_detSubmod_iff W).mp d.2)]⟩⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

lemma mapDToM1_surjective : Function.Surjective (mapDToM1 W) := by
  rintro ⟨x, y, hy⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨⟨reynoldsDet W p, ⟨p, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  change mkDR1 W (reynoldsDet W p) = x
  rw [← eDetDR1_mk, ← hy]
  rfl

lemma reynoldsDet_mul_mem_BplusD {x : SymBi ℓ} (hx : x ∈ hilbertIdealW W) (r : SymBi ℓ) :
    (⟨reynoldsDet W (r * x), ⟨r * x, rfl⟩⟩ : detSubmod W) ∈ BplusD W := by
  change x ∈ Submodule.span (SymBi ℓ) (posInv W : Set (SymBi ℓ)) at hx
  induction hx using Submodule.span_induction generalizing r with
  | mem f hf =>
    have hmul : reynoldsDet W (r * f) = f * reynoldsDet W r := by
      rw [reynoldsDet_mul_inv W r hf.1, mul_comm]
    exact Submodule.subset_span ⟨f, hf, ⟨reynoldsDet W r, ⟨r, rfl⟩⟩, hmul⟩
  | zero =>
    have h0 : (⟨reynoldsDet W (r * 0), ⟨r * 0, rfl⟩⟩ : detSubmod W) = 0 := by
      apply Subtype.ext; simp
    rw [h0]; exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    have hadd : (⟨reynoldsDet W (r * (u + v)), ⟨r * (u + v), rfl⟩⟩ : detSubmod W) =
        ⟨reynoldsDet W (r * u), ⟨r * u, rfl⟩⟩ + ⟨reynoldsDet W (r * v), ⟨r * v, rfl⟩⟩ := by
      apply Subtype.ext
      change reynoldsDet W (r * (u + v)) = reynoldsDet W (r * u) + reynoldsDet W (r * v)
      rw [mul_add, map_add]
    rw [hadd]; exact Submodule.add_mem _ (hu r) (hv r)
  | smul s u _ hu =>
    have hsm : (⟨reynoldsDet W (r * (s • u)), ⟨r * (s • u), rfl⟩⟩ : detSubmod W) =
        ⟨reynoldsDet W ((r * s) * u), ⟨(r * s) * u, rfl⟩⟩ := by
      apply Subtype.ext
      change reynoldsDet W (r * (s • u)) = reynoldsDet W ((r * s) * u)
      rw [smul_eq_mul, mul_assoc]
    rw [hsm]; exact hu (r * s)

lemma ker_mapDToM1 : LinearMap.ker (mapDToM1 W) = BplusD W := by
  apply le_antisymm
  · intro d hd
    have hmem : d.1 ∈ hilbertIdealW W := by
      have h0 : mkDR1 W d.1 = 0 := congrArg Subtype.val hd
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hself : d = ⟨reynoldsDet W (1 * d.1), ⟨1 * d.1, rfl⟩⟩ := by
      apply Subtype.ext
      rw [one_mul]
      exact (reynoldsDet_eq_self W ((mem_detSubmod_iff W).mp d.2)).symm
    rw [hself]
    exact reynoldsDet_mul_mem_BplusD W hmem 1
  · rw [BplusD, Submodule.span_le]
    rintro d ⟨f, hf, d', hfd⟩
    change mapDToM1 W d = 0
    apply Subtype.ext
    change mkDR1 W d.1 = 0
    rw [hfd]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span hf))

/-- Equivalence `(D / B_+ D) ≃ₗ[ℂ] M^(1)(W)` for a given `Fintype W`. -/
def equivQuotDToM1 : (detSubmod W ⧸ BplusD W) ≃ₗ[ℂ] M1 W :=
  (Submodule.quotEquivOfEq (BplusD W) (LinearMap.ker (mapDToM1 W)) (ker_mapDToM1 W).symm).trans
    (LinearMap.quotKerEquivOfSurjective (mapDToM1 W) (mapDToM1_surjective W))

lemma equivQuotDToM1_mk (d : detSubmod W) :
    equivQuotDToM1 W (Submodule.Quotient.mk d) = mapDToM1 W d := rfl

lemma reynolds_m1_fintype :
    ∃ Φ : M1 W ≃ₗ[ℂ] (detSubmod W ⧸ BplusD W),
      (∀ g : W, ∀ x : M1 W, Φ (actM1 W g x) = actQuotD W g (Φ x)) ∧
      (∀ a b : ℕ, ∀ x : M1 W, x ∈ M1Bideg W a b ↔ Φ x ∈ quotDBideg W a b) := by
  let Ψ := equivQuotDToM1 W
  refine ⟨Ψ.symm, ?_, ?_⟩
  · intro g x
    obtain ⟨q, rfl⟩ := Ψ.surjective x
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearEquiv.symm_apply_apply]
    apply Ψ.injective
    rw [LinearEquiv.apply_symm_apply]
    change actM1 W g (mapDToM1 W d) = mapDToM1 W (actDetSubmod W g d)
    apply Subtype.ext
    rfl
  · intro a b x
    obtain ⟨q, rfl⟩ := Ψ.surjective x
    rw [LinearEquiv.symm_apply_apply]
    constructor
    · rintro ⟨p, hp, hpx⟩
      have hdp : reynoldsDet W p ∈ bidegBi ℓ a b := reynoldsDet_mem_bideg W hp
      let d : detSubmod W := ⟨reynoldsDet W p, ⟨p, rfl⟩⟩
      have hq : q = Submodule.Quotient.mk d := by
        apply Ψ.injective
        rw [show Ψ (Submodule.Quotient.mk d) = mapDToM1 W d from equivQuotDToM1_mk W d]
        apply Subtype.ext
        change (Ψ q).1 = mkDR1 W (reynoldsDet W p)
        have hpx' : mkDR1 W p = (Ψ q).1 := hpx
        rw [← eDetDR1_mk, hpx']
        rcases (Ψ q).2 with ⟨y, hy⟩
        rw [← hy]
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
        change eDetDR1 W (mkDR1 W u) = eDetDR1 W (eDetDR1 W (mkDR1 W u))
        rw [eDetDR1_mk, eDetDR1_mk, reynoldsDet_eq_self W (diagAct_reynoldsDet W · u)]
      rw [hq]
      exact ⟨d, hdp, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      refine ⟨d.1, hd, ?_⟩
      change mkDR1 W d.1 = (equivQuotDToM1 W (Submodule.Quotient.mk d)).1
      rw [equivQuotDToM1_mk]
      rfl

/-! ### Part (ii): `M^(2)(W) = e_ε((A / A I) ⊗ ε) ≅ (D^2 / B_+ D^2) ⊗ ε` for real `W` -/

/-- The alternating ideal `A = S D`. -/
def altIdeal : Ideal (SymBi ℓ) := Ideal.span (detSubmod W : Set (SymBi ℓ))

lemma altIdeal_stable (g : W) {p : SymBi ℓ} (hp : p ∈ altIdeal W) :
    diagAct g.1 p ∈ altIdeal W := by
  change p ∈ Submodule.span (SymBi ℓ) (detSubmod W : Set (SymBi ℓ)) at hp
  induction hp using Submodule.span_induction with
  | mem d hd =>
    rw [(mem_detSubmod_iff W).mp hd g, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hd)
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul r _ _ hb => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb

/-- The `ℂ`-submodule `A` of `S`. -/
abbrev altSubmod : Submodule ℂ (SymBi ℓ) := (altIdeal W).restrictScalars ℂ

/-- The submodule `A I ⊆ A`. -/
def altMulI : Submodule ℂ (altSubmod W) :=
  ((altIdeal W * hilbertIdealW W).restrictScalars ℂ).comap (altSubmod W).subtype

lemma altMulI_stable (g : W) {x : altSubmod W} (hx : x ∈ altMulI W) :
    (⟨diagAct g.1 x.1, altIdeal_stable W g x.2⟩ : altSubmod W) ∈ altMulI W := by
  change diagAct g.1 x.1 ∈ altIdeal W * hilbertIdealW W
  have hx' : x.1 ∈ altIdeal W * hilbertIdealW W := hx
  refine Submodule.mul_induction_on hx' ?_ ?_
  · intro a ha b hb
    rw [map_mul]
    exact Ideal.mul_mem_mul (altIdeal_stable W g ha) (hilbertIdealW_stable W g hb)
  · intro u v hu hv
    rw [map_add]
    exact Ideal.add_mem _ hu hv

/-- The quotient `A / A I`. -/
abbrev DR2Base := altSubmod W ⧸ altMulI W

/-- Action of `g ∈ W` on `A`. -/
def actAltSubmod (g : W) : altSubmod W →ₗ[ℂ] altSubmod W where
  toFun x := ⟨diagAct g.1 x.1, altIdeal_stable W g x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

/-- Action of `g ∈ W` on `A / A I`. -/
def actDR2Base (g : W) : DR2Base W →ₗ[ℂ] DR2Base W :=
  Submodule.mapQ (altMulI W) (altMulI W) (actAltSubmod W g) fun _ hx => altMulI_stable W g hx

/-- `ε`-twisted `W`-action on `(A / A I) ⊗ ε`: `g` acts by `det(g) • actDR2Base g`. -/
def actDR2Twisted (g : W) : DR2Base W →ₗ[ℂ] DR2Base W :=
  eps W g • actDR2Base W g

/-- Determinantal projector `e_ε` on `(A / A I) ⊗ ε`. -/
def eDetDR2Twisted : DR2Base W →ₗ[ℂ] DR2Base W :=
  (Fintype.card W : ℂ)⁻¹ • ∑ g : W, (eps W g)⁻¹ • actDR2Twisted W g

lemma eDetDR2Twisted_eq_triv :
    eDetDR2Twisted W = (Fintype.card W : ℂ)⁻¹ • ∑ g : W, actDR2Base W g := by
  apply LinearMap.ext
  intro x
  simp only [eDetDR2Twisted, actDR2Twisted, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [smul_smul, inv_mul_cancel₀ (eps_ne_zero W g), one_smul]

lemma reynoldsTriv_mem_altIdeal {p : SymBi ℓ} (hp : p ∈ altIdeal W) :
    reynoldsTriv W p ∈ altIdeal W := by
  rw [reynoldsTriv_apply]
  exact ((altIdeal W).restrictScalars ℂ).smul_mem _
    (((altIdeal W).restrictScalars ℂ).sum_mem fun g _ => altIdeal_stable W g hp)

lemma eDetDR2Twisted_mk (x : altSubmod W) :
    eDetDR2Twisted W (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨reynoldsTriv W x.1, reynoldsTriv_mem_altIdeal W x.2⟩ := by
  rw [eDetDR2Twisted_eq_triv]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  have hterm : ∀ g : W, actDR2Base W g (Submodule.Quotient.mk x) =
      (altMulI W).mkQ (actAltSubmod W g x) := fun _ => rfl
  simp_rw [hterm]
  rw [← map_sum (altMulI W).mkQ, ← map_smul (altMulI W).mkQ]
  change (altMulI W).mkQ _ = (altMulI W).mkQ _
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_smul, AddSubmonoidClass.coe_finsetSum]
  exact (reynoldsTriv_apply W x.1).symm

/-- `M^(2)(W) = e_ε((A / A I) ⊗ ε)`. -/
def M2 : Submodule ℂ (DR2Base W) := LinearMap.range (eDetDR2Twisted W)

lemma actDR2Base_eDetDR2Twisted (g : W) (y : DR2Base W) :
    actDR2Base W g (eDetDR2Twisted W y) = eDetDR2Twisted W y := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [eDetDR2Twisted_mk]
  change Submodule.Quotient.mk (actAltSubmod W g ⟨reynoldsTriv W x.1, _⟩) = _
  congr 1
  apply Subtype.ext
  exact diagAct_reynoldsTriv W g x.1

/-- `W`-action on `M^(2)(W)` (inherited from `(A / A I) ⊗ ε`). -/
def actM2 (g : W) : M2 W →ₗ[ℂ] M2 W where
  toFun x := ⟨actDR2Twisted W g x.1, by
    rcases x.2 with ⟨y, hy⟩
    refine ⟨eps W g • y, ?_⟩
    rw [map_smul, hy, ← hy]
    change eps W g • eDetDR2Twisted W y = eps W g • actDR2Base W g (eDetDR2Twisted W y)
    rw [actDR2Base_eDetDR2Twisted]⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

/-- The submodule `D^2 = span_ℂ {α β | α, β ∈ D} ⊆ S`. -/
def D2Submod : Submodule ℂ (SymBi ℓ) :=
  Submodule.span ℂ {p : SymBi ℓ | ∃ α ∈ detSubmod W, ∃ β ∈ detSubmod W, p = α * β}

lemma D2Submod_le_altSubmod : D2Submod W ≤ altSubmod W := by
  rw [D2Submod, Submodule.span_le]
  rintro p ⟨α, hα, β, _, rfl⟩
  exact Ideal.mul_mem_right β (altIdeal W) (Ideal.subset_span hα)

/-- The submodule `B_+ D^2 ⊆ D^2`. -/
def BplusD2 : Submodule ℂ (D2Submod W) :=
  Submodule.span ℂ {u : D2Submod W | ∃ f ∈ posInv W, ∃ v : D2Submod W, u.1 = f * v.1}

/-- The `ε`-twisted `W`-action on `(D^2 / B_+ D^2) ⊗ ε` (since `D^2 ⊆ S^W`, `g` acts by `det(g)`). -/
def actQuotD2Twisted (g : W) : (D2Submod W ⧸ BplusD2 W) →ₗ[ℂ] (D2Submod W ⧸ BplusD2 W) :=
  eps W g • LinearMap.id

/-- Bidegree `(a, b)` subspace of `M^(2)(W)`. -/
def M2Bideg (a b : ℕ) : Submodule ℂ (M2 W) :=
  (((bidegBi ℓ a b).comap (altSubmod W).subtype).map (altMulI W).mkQ).comap (M2 W).subtype

/-- Bidegree `(a, b)` subspace of `(D^2 / B_+ D^2) ⊗ ε`. -/
def quotD2Bideg (a b : ℕ) : Submodule ℂ (D2Submod W ⧸ BplusD2 W) :=
  ((bidegBi ℓ a b).comap (D2Submod W).subtype).map (BplusD2 W).mkQ

lemma D2Submod_le_inv (hreal : ∀ g : W, (eps W g) ^ 2 = 1) {p : SymBi ℓ} (hp : p ∈ D2Submod W) :
    p ∈ invSubalg W := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    rcases hq with ⟨α, hα, β, hβ, rfl⟩
    intro g
    rw [map_mul, (mem_detSubmod_iff W).mp hα g, (mem_detSubmod_iff W).mp hβ g,
      smul_mul_smul_comm, ← sq, hreal g, one_smul]
  | zero => exact (invSubalg W).zero_mem
  | add _ _ _ _ ha hb => exact (invSubalg W).add_mem ha hb
  | smul c _ _ ha => exact (invSubalg W).smul_mem ha c

lemma reynoldsTriv_mul_det (hreal : ∀ g : W, (eps W g) ^ 2 = 1)
    (p : SymBi ℓ) {α : SymBi ℓ} (hα : α ∈ detSubmod W) :
    reynoldsTriv W (p * α) = reynoldsDet W p * α := by
  rw [reynoldsTriv_apply, reynoldsDet_apply, smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  have hinv : eps W g = (eps W g)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa [sq] using hreal g
  rw [map_mul, (mem_detSubmod_iff W).mp hα g, mul_smul_comm, smul_mul_assoc, ← hinv]

lemma reynoldsTriv_mul_altIdeal (hreal : ∀ g : W, (eps W g) ^ 2 = 1)
    {x : SymBi ℓ} (hx : x ∈ altIdeal W) (r : SymBi ℓ) :
    reynoldsTriv W (r * x) ∈ D2Submod W := by
  change x ∈ Submodule.span (SymBi ℓ) (detSubmod W : Set (SymBi ℓ)) at hx
  induction hx using Submodule.span_induction generalizing r with
  | mem α hα =>
    rw [reynoldsTriv_mul_det W hreal r hα]
    exact Submodule.subset_span ⟨reynoldsDet W r, ⟨r, rfl⟩, α, hα, rfl⟩
  | zero => simp
  | add u v _ _ hu hv =>
    rw [mul_add, map_add]
    exact Submodule.add_mem _ (hu r) (hv r)
  | smul s u _ hu =>
    rw [smul_eq_mul, ← mul_assoc]
    exact hu (r * s)

lemma reynoldsTriv_altIdeal (hreal : ∀ g : W, (eps W g) ^ 2 = 1)
    {x : SymBi ℓ} (hx : x ∈ altIdeal W) : reynoldsTriv W x ∈ D2Submod W := by
  simpa only [one_mul] using reynoldsTriv_mul_altIdeal W hreal hx 1

lemma reynoldsTriv_altMulI_mem_map (hreal : ∀ g : W, (eps W g) ^ 2 = 1)
    {x : SymBi ℓ} (hx : x ∈ altIdeal W * hilbertIdealW W) :
    reynoldsTriv W x ∈ (BplusD2 W).map (D2Submod W).subtype := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha y hy
    change y ∈ Submodule.span (SymBi ℓ) (posInv W : Set (SymBi ℓ)) at hy
    induction hy using Submodule.span_induction generalizing a with
    | mem f hf =>
      have hmul : reynoldsTriv W (a * f) = f * reynoldsTriv W a := by
        rw [reynoldsTriv_mul_inv W a hf.1, mul_comm]
      let u : D2Submod W := ⟨reynoldsTriv W (a * f),
        reynoldsTriv_altIdeal W hreal (Ideal.mul_mem_right f _ ha)⟩
      exact ⟨u, Submodule.subset_span ⟨f, hf, ⟨reynoldsTriv W a, reynoldsTriv_altIdeal W hreal ha⟩, hmul⟩, rfl⟩
    | zero => simp
    | add u v _ _ hu hv =>
      rw [mul_add, map_add]
      exact Submodule.add_mem _ (hu a ha) (hv a ha)
    | smul r u _ hu =>
      rw [smul_eq_mul, ← mul_assoc]
      exact hu (a * r) (Ideal.mul_mem_right r _ ha)
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv

lemma reynoldsTriv_altMulI_mem_BplusD2 (hreal : ∀ g : W, (eps W g) ^ 2 = 1)
    {x : SymBi ℓ} (hx : x ∈ altIdeal W * hilbertIdealW W) :
    (⟨reynoldsTriv W x, reynoldsTriv_altIdeal W hreal (Ideal.mul_le_left hx)⟩ : D2Submod W) ∈
      BplusD2 W := by
  obtain ⟨u, hu, heq⟩ := reynoldsTriv_altMulI_mem_map W hreal hx
  have hsub : u = ⟨reynoldsTriv W x, reynoldsTriv_altIdeal W hreal (Ideal.mul_le_left hx)⟩ :=
    Subtype.ext heq
  rwa [← hsub]

/-- Canonical surjection `D^2 →ₗ[ℂ] M^(2)(W)` when `ε^2 = 1`. -/
def mapD2ToM2 (hreal : ∀ g : W, (eps W g) ^ 2 = 1) : D2Submod W →ₗ[ℂ] M2 W where
  toFun u :=
    let x : altSubmod W := ⟨u.1, D2Submod_le_altSubmod W u.2⟩
    ⟨Submodule.Quotient.mk x, ⟨Submodule.Quotient.mk x, by
      rw [eDetDR2Twisted_mk]
      congr 1
      apply Subtype.ext
      exact reynoldsTriv_eq_self W (D2Submod_le_inv W hreal u.2)⟩⟩
  map_add' u v := by
    apply Subtype.ext
    change (altMulI W).mkQ ⟨u.1 + v.1, _⟩ = (altMulI W).mkQ ⟨u.1, _⟩ + (altMulI W).mkQ ⟨v.1, _⟩
    rw [← map_add]
    rfl
  map_smul' c u := by
    apply Subtype.ext
    change (altMulI W).mkQ ⟨c • u.1, _⟩ = c • (altMulI W).mkQ ⟨u.1, _⟩
    rw [← map_smul]
    rfl

lemma mapD2ToM2_surjective (hreal : ∀ g : W, (eps W g) ^ 2 = 1) :
    Function.Surjective (mapD2ToM2 W hreal) := by
  rintro ⟨x, y, hy⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨⟨reynoldsTriv W a.1, reynoldsTriv_altIdeal W hreal a.2⟩, ?_⟩
  apply Subtype.ext
  change Submodule.Quotient.mk ⟨reynoldsTriv W a.1, _⟩ = x
  rw [← hy, eDetDR2Twisted_mk]

lemma ker_mapD2ToM2 (hreal : ∀ g : W, (eps W g) ^ 2 = 1) :
    LinearMap.ker (mapD2ToM2 W hreal) = BplusD2 W := by
  apply le_antisymm
  · intro u hu
    have h0 : (Submodule.Quotient.mk (⟨u.1, D2Submod_le_altSubmod W u.2⟩ : altSubmod W) : DR2Base W) = 0 :=
      congrArg Subtype.val hu
    have hmem : u.1 ∈ altIdeal W * hilbertIdealW W := (Submodule.Quotient.mk_eq_zero (altMulI W)).mp h0
    have hself : u = ⟨reynoldsTriv W u.1, reynoldsTriv_altIdeal W hreal (Ideal.mul_le_left hmem)⟩ :=
      Subtype.ext (reynoldsTriv_eq_self W (D2Submod_le_inv W hreal u.2)).symm
    rw [hself]
    exact reynoldsTriv_altMulI_mem_BplusD2 W hreal hmem
  · rw [BplusD2, Submodule.span_le]
    rintro u ⟨f, hf, v, hfv⟩
    change mapD2ToM2 W hreal u = 0
    apply Subtype.ext
    change (Submodule.Quotient.mk (⟨u.1, D2Submod_le_altSubmod W u.2⟩ : altSubmod W) : DR2Base W) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change u.1 ∈ altIdeal W * hilbertIdealW W
    rw [hfv, mul_comm f v.1]
    exact Ideal.mul_mem_mul (D2Submod_le_altSubmod W v.2) (Ideal.subset_span hf)

/-- Equivalence `(D^2 / B_+ D^2) ≃ₗ[ℂ] M^(2)(W)` for a given `Fintype W`. -/
def equivQuotD2ToM2 (hreal : ∀ g : W, (eps W g) ^ 2 = 1) :
    (D2Submod W ⧸ BplusD2 W) ≃ₗ[ℂ] M2 W :=
  (Submodule.quotEquivOfEq (BplusD2 W) (LinearMap.ker (mapD2ToM2 W hreal))
      (ker_mapD2ToM2 W hreal).symm).trans
    (LinearMap.quotKerEquivOfSurjective (mapD2ToM2 W hreal) (mapD2ToM2_surjective W hreal))

lemma equivQuotD2ToM2_mk (hreal : ∀ g : W, (eps W g) ^ 2 = 1) (u : D2Submod W) :
    equivQuotD2ToM2 W hreal (Submodule.Quotient.mk u) = mapD2ToM2 W hreal u := rfl

lemma reynolds_m2_fintype (hreal : ∀ g : W, (eps W g) ^ 2 = 1) :
    ∃ Ψ : M2 W ≃ₗ[ℂ] (D2Submod W ⧸ BplusD2 W),
      (∀ g : W, ∀ x : M2 W, Ψ (actM2 W g x) = actQuotD2Twisted W g (Ψ x)) ∧
      (∀ a b : ℕ, ∀ x : M2 W, x ∈ M2Bideg W a b ↔ Ψ x ∈ quotD2Bideg W a b) := by
  let Φ := equivQuotD2ToM2 W hreal
  refine ⟨Φ.symm, ?_, ?_⟩
  · intro g x
    obtain ⟨q, rfl⟩ := Φ.surjective x
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearEquiv.symm_apply_apply]
    apply Φ.injective
    rw [LinearEquiv.apply_symm_apply]
    change actM2 W g (mapD2ToM2 W hreal u) = Φ (eps W g • Submodule.Quotient.mk u)
    rw [map_smul]
    change actM2 W g (mapD2ToM2 W hreal u) = eps W g • mapD2ToM2 W hreal u
    apply Subtype.ext
    change actDR2Twisted W g (Submodule.Quotient.mk ⟨u.1, _⟩) =
      eps W g • Submodule.Quotient.mk ⟨u.1, _⟩
    simp only [actDR2Twisted, LinearMap.smul_apply]
    congr 1
    change Submodule.Quotient.mk (actAltSubmod W g ⟨u.1, _⟩) = Submodule.Quotient.mk ⟨u.1, _⟩
    congr 1
    apply Subtype.ext
    exact D2Submod_le_inv W hreal u.2 g
  · intro a b x
    obtain ⟨q, rfl⟩ := Φ.surjective x
    rw [LinearEquiv.symm_apply_apply]
    constructor
    · rintro ⟨p, hp, hpx⟩
      have hdp : reynoldsTriv W p.1 ∈ bidegBi ℓ a b := reynoldsTriv_mem_bideg W hp
      let u : D2Submod W := ⟨reynoldsTriv W p.1, reynoldsTriv_altIdeal W hreal p.2⟩
      have hq : q = Submodule.Quotient.mk u := by
        apply Φ.injective
        rw [show Φ (Submodule.Quotient.mk u) = mapD2ToM2 W hreal u from equivQuotD2ToM2_mk W hreal u]
        apply Subtype.ext
        change (Φ q).1 = Submodule.Quotient.mk ⟨reynoldsTriv W p.1, _⟩
        have hpx' : Submodule.Quotient.mk p = (Φ q).1 := hpx
        rw [← eDetDR2Twisted_mk, hpx']
        rcases (Φ q).2 with ⟨y, hy⟩
        rw [← hy]
        obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [eDetDR2Twisted_mk, eDetDR2Twisted_mk]
        congr 1
        apply Subtype.ext
        exact (reynoldsTriv_eq_self W (diagAct_reynoldsTriv W · a'.1)).symm
      rw [hq]
      exact ⟨u, hdp, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u.1, D2Submod_le_altSubmod W u.2⟩, hu, ?_⟩
      change Submodule.Quotient.mk ⟨u.1, _⟩ = (equivQuotD2ToM2 W hreal (Submodule.Quotient.mk u)).1
      rw [equivQuotD2ToM2_mk]
      rfl

end WithFintype

/-- Construct the `Subgroup (GL (Fin ℓ) ℂ)` corresponding to a finite matrix group
`W : Finset (Matrix (Fin ℓ) (Fin ℓ) ℂ)`. -/
private def subgroupOfFinset {ℓ : ℕ} (W : Finset (Matrix (Fin ℓ) (Fin ℓ) ℂ))
    (h1 : (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ∈ W)
    (hmul : ∀ g ∈ W, ∀ h ∈ W, g * h ∈ W)
    (hinv : ∀ g ∈ W, IsUnit g.det ∧ g⁻¹ ∈ W) :
    Subgroup (GeneralLinearGroup (Fin ℓ) ℂ) where
  carrier := {u | (u : Matrix (Fin ℓ) (Fin ℓ) ℂ) ∈ W}
  one_mem' := h1
  mul_mem' {a b} ha hb := hmul _ ha _ hb
  inv_mem' {a} ha := by
    have hunit := (hinv _ ha).1
    have hmem := (hinv _ ha).2
    have heq : ((a⁻¹ : GeneralLinearGroup (Fin ℓ) ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ) =
        ((a : Matrix (Fin ℓ) (Fin ℓ) ℂ))⁻¹ := by
      have hmul1 : ((a : Matrix (Fin ℓ) (Fin ℓ) ℂ)) *
          ((a⁻¹ : GeneralLinearGroup (Fin ℓ) ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ) = 1 := by
        exact_mod_cast Units.mul_inv a
      calc ((a⁻¹ : GeneralLinearGroup (Fin ℓ) ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ)
          = ((a : Matrix (Fin ℓ) (Fin ℓ) ℂ))⁻¹ *
              (((a : Matrix (Fin ℓ) (Fin ℓ) ℂ)) *
                ((a⁻¹ : GeneralLinearGroup (Fin ℓ) ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ)) := by
            rw [← mul_assoc, Matrix.nonsing_inv_mul _ hunit, one_mul]
        _ = ((a : Matrix (Fin ℓ) (Fin ℓ) ℂ))⁻¹ := by rw [hmul1, mul_one]
    change ((a⁻¹ : GeneralLinearGroup (Fin ℓ) ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ) ∈ W
    rw [heq]
    exact hmem

private lemma subgroupOfFinset_mem_iff {ℓ : ℕ} (W : Finset (Matrix (Fin ℓ) (Fin ℓ) ℂ))
    (h1 : (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ∈ W)
    (hmul : ∀ g ∈ W, ∀ h ∈ W, g * h ∈ W)
    (hinv : ∀ g ∈ W, IsUnit g.det ∧ g⁻¹ ∈ W)
    (g : Matrix (Fin ℓ) (Fin ℓ) ℂ) :
    g ∈ W ↔ ∃ u : subgroupOfFinset W h1 hmul hinv, (u.1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) = g := by
  constructor
  · intro hg
    have hu : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).mpr (hinv g hg).1
    exact ⟨⟨hu.unit, by simpa [subgroupOfFinset] using hg⟩, hu.unit_spec⟩
  · rintro ⟨u, rfl⟩
    exact u.2

private lemma subgroupOfFinset_finite {ℓ : ℕ} (W : Finset (Matrix (Fin ℓ) (Fin ℓ) ℂ))
    (h1 : (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ∈ W)
    (hmul : ∀ g ∈ W, ∀ h ∈ W, g * h ∈ W)
    (hinv : ∀ g ∈ W, IsUnit g.det ∧ g⁻¹ ∈ W) :
    Finite (subgroupOfFinset W h1 hmul hinv) := by
  refine Finite.of_injective
    (fun u : subgroupOfFinset W h1 hmul hinv => (⟨(u.1 : Matrix (Fin ℓ) (Fin ℓ) ℂ), u.2⟩ : W)) ?_
  intro u v huv
  apply Subtype.ext
  apply Units.ext
  exact congrArg Subtype.val huv

/-- **Lemma `lem:reynolds(i)`**: For any finite matrix group `W ⊆ GL(ℓ, ℂ)` acting diagonally
on `S = Sym(V* ⊕ V)` (in particular, any finite complex reflection group), there is a
bigraded `W`-module isomorphism `M^(1)(W) = e_ε(S / I) ≅ D / B_+ D`. -/
theorem reynolds_m1 (ℓ : ℕ) (W : Finset (Matrix (Fin ℓ) (Fin ℓ) ℂ))
    (hgroup : (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ∈ W ∧
      (∀ g ∈ W, ∀ h ∈ W, g * h ∈ W) ∧
      (∀ g ∈ W, IsUnit g.det ∧ g⁻¹ ∈ W)) :
    ∃ (G : Subgroup (GeneralLinearGroup (Fin ℓ) ℂ)) (_ : Fintype G),
      (∀ g : Matrix (Fin ℓ) (Fin ℓ) ℂ, g ∈ W ↔ ∃ u : G, (u.1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) = g) ∧
      ∃ Φ : M1 G ≃ₗ[ℂ] (detSubmod G ⧸ BplusD G),
        (∀ g : G, ∀ x : M1 G, Φ (actM1 G g x) = actQuotD G g (Φ x)) ∧
        (∀ a b : ℕ, ∀ x : M1 G, x ∈ M1Bideg G a b ↔ Φ x ∈ quotDBideg G a b) := by
  let G := subgroupOfFinset W hgroup.1 hgroup.2.1 hgroup.2.2
  have : Finite G := subgroupOfFinset_finite W hgroup.1 hgroup.2.1 hgroup.2.2
  let : Fintype G := Fintype.ofFinite G
  exact ⟨G, inferInstance, subgroupOfFinset_mem_iff W hgroup.1 hgroup.2.1 hgroup.2.2,
    reynolds_m1_fintype G⟩

/-- **Lemma `lem:reynolds(ii)`**: For any finite matrix group `W ⊆ GL(ℓ, ℂ)` with
`det(g)^2 = 1` for all `g ∈ W` (in particular, any finite real reflection group),
there is a bigraded `W`-module isomorphism
`M^(2)(W) = e_ε((A / A I) ⊗ ε) ≅ (D^2 / B_+ D^2) ⊗ ε`. -/
theorem reynolds_m2 (ℓ : ℕ) (W : Finset (Matrix (Fin ℓ) (Fin ℓ) ℂ))
    (hgroup : (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ∈ W ∧
      (∀ g ∈ W, ∀ h ∈ W, g * h ∈ W) ∧
      (∀ g ∈ W, IsUnit g.det ∧ g⁻¹ ∈ W))
    (hreal : ∀ g ∈ W, g.det ^ 2 = 1) :
    ∃ (G : Subgroup (GeneralLinearGroup (Fin ℓ) ℂ)) (_ : Fintype G),
      (∀ g : Matrix (Fin ℓ) (Fin ℓ) ℂ, g ∈ W ↔ ∃ u : G, (u.1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) = g) ∧
      ∃ Ψ : M2 G ≃ₗ[ℂ] (D2Submod G ⧸ BplusD2 G),
        (∀ g : G, ∀ x : M2 G, Ψ (actM2 G g x) = actQuotD2Twisted G g (Ψ x)) ∧
        (∀ a b : ℕ, ∀ x : M2 G, x ∈ M2Bideg G a b ↔ Ψ x ∈ quotD2Bideg G a b) := by
  let G := subgroupOfFinset W hgroup.1 hgroup.2.1 hgroup.2.2
  have : Finite G := subgroupOfFinset_finite W hgroup.1 hgroup.2.1 hgroup.2.2
  let : Fintype G := Fintype.ofFinite G
  have hrealG : ∀ u : G, (eps G u) ^ 2 = 1 := fun u => hreal _ u.2
  exact ⟨G, inferInstance, subgroupOfFinset_mem_iff W hgroup.1 hgroup.2.1 hgroup.2.2,
    reynolds_m2_fintype G hrealG⟩

end FiniteGroup

#print axioms reynolds_m1
#print axioms reynolds_m2
end Stump
