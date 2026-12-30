import Product
import Tail
import Density
import KernelTools
import KPoint
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bachoc–Vallentin three-point SDP (`ThreePoint.lean`)

Formalizes the three-point part of Section 4 of the paper:
- Compact domains `Set.Icc (-1 : ℝ) s` (representing `D_0 = {(t, t, 1) : -1 ≤ t ≤ s}`)
  and `BVD s` (sorted triples `(u, v, t) ∈ [-1, s]^3` with PSD Gram matrix
  `1 + 2 u v t - u^2 - v^2 - t^2 ≥ 0`).
- Concrete definitions of Bachoc–Vallentin's degree-`d` primal program [BV, §4, p. 12]
  (`BVPrimalFeasible`, `bvPrimalVal`) and dual program [BV, Theorem 4.2, p. 13]
  (`BVDualFeasible`, `bvDualVal`).
- Weak duality `bv_weak_duality` (`bvPrimalVal ≤ bvDualVal`).
- Product-measure feasibility `bv_product_feasible` (`1 + L ≤ bvPrimalVal` uniformly in `d`),
  using the `q = 1` anchored inequality, Bachoc–Vallentin Theorems 3.1–3.2 Gram
  factorization `Y_k = E_k E_kᵀ`, `S_3`-permutation symmetry, and `caratheodory_measure_compression`.
- Delsarte upper bound `bv_dual_le_delsartePoly`.
-/

open MeasureTheory Filter Topology Real
open scoped BigOperators Matrix RealInnerProductSpace

namespace KissingSDP

/-! ### Part 1: Three-point domains, sorting, and PSD trace pairing -/

/-- Sort three real numbers into nondecreasing order `(u, v, t)` with `u ≤ v ≤ t`. -/
def sort3 (a b c : ℝ) : ℝ × ℝ × ℝ :=
  (min a (min b c), a + b + c - min a (min b c) - max a (max b c), max a (max b c))

lemma continuous_sort3 : Continuous (fun p : ℝ × ℝ × ℝ => sort3 p.1 p.2.1 p.2.2) := by
  unfold sort3
  have h1 : Continuous (fun p : ℝ × ℝ × ℝ => min p.1 (min p.2.1 p.2.2)) :=
    continuous_fst.min ((continuous_fst.comp continuous_snd).min (continuous_snd.comp continuous_snd))
  have h3 : Continuous (fun p : ℝ × ℝ × ℝ => max p.1 (max p.2.1 p.2.2)) :=
    continuous_fst.max ((continuous_fst.comp continuous_snd).max (continuous_snd.comp continuous_snd))
  have h2 : Continuous (fun p : ℝ × ℝ × ℝ =>
      p.1 + p.2.1 + p.2.2 - min p.1 (min p.2.1 p.2.2) - max p.1 (max p.2.1 p.2.2)) :=
    (((continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)).sub h1).sub h3
  exact h1.prodMk (h2.prodMk h3)

lemma sort3_is_perm (a b c : ℝ) :
    sort3 a b c = (a, b, c) ∨ sort3 a b c = (a, c, b) ∨
    sort3 a b c = (b, a, c) ∨ sort3 a b c = (b, c, a) ∨
    sort3 a b c = (c, a, b) ∨ sort3 a b c = (c, b, a) := by
  unfold sort3
  rcases le_total a b with hab | hba <;>
  rcases le_total b c with hbc | hcb <;>
  rcases le_total a c with hac | hca
  · left; simp [min_eq_left hbc, min_eq_left hab, max_eq_right hbc, max_eq_right hac]; ring
  · left; have : a = c := le_antisymm (hab.trans hbc) hca
    have : a = b := le_antisymm hab (by linarith)
    subst_vars; simp
  · right; left; simp [min_eq_right hcb, min_eq_left hac, max_eq_left hcb, max_eq_right hab]; ring
  · right; right; right; right; left
    simp [min_eq_right hcb, min_eq_right hca, max_eq_left hcb, max_eq_right hab]
  · right; right; left
    simp [min_eq_left hbc, min_eq_right hba, max_eq_right hbc, max_eq_right hac]; ring
  · right; right; right; left
    simp [min_eq_left hbc, min_eq_right hba, max_eq_right hbc, max_eq_left hca]; ring
  · right; right; right; right; right
    have : a = c := le_antisymm hac (hcb.trans hba)
    have : b = c := le_antisymm (by linarith) hcb
    subst_vars; simp
  · right; right; right; right; right
    simp [min_eq_right hcb, min_eq_right hca, max_eq_left hcb, max_eq_left hba]

lemma sort3_ordered (a b c : ℝ) :
    (sort3 a b c).1 ≤ (sort3 a b c).2.1 ∧ (sort3 a b c).2.1 ≤ (sort3 a b c).2.2 := by
  unfold sort3
  rcases le_total a b with hab | hba <;>
  rcases le_total b c with hbc | hcb <;>
  rcases le_total a c with hac | hca <;>
  simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;>
  constructor <;> linarith

lemma sort3_mem_Icc {a b c lo hi : ℝ}
    (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi) (hc : c ∈ Set.Icc lo hi) :
    (sort3 a b c).1 ∈ Set.Icc lo hi ∧
    (sort3 a b c).2.1 ∈ Set.Icc lo hi ∧
    (sort3 a b c).2.2 ∈ Set.Icc lo hi := by
  rcases sort3_is_perm a b c with h | h | h | h | h | h <;> rw [h] <;> exact ⟨‹_›, ‹_›, ‹_›⟩

lemma gram3_det_nonneg {n : ℕ} (x y z : Sphere n) :
    0 ≤ 1 + 2 * sphereDot x y * sphereDot x z * sphereDot y z -
      (sphereDot x y) ^ 2 - (sphereDot x z) ^ 2 - (sphereDot y z) ^ 2 := by
  set u := sphereDot x y
  set v := sphereDot x z
  set t := sphereDot y z
  let y_perp : EuclideanSpace ℝ (Fin n) := y.1 - u • x.1
  let z_perp : EuclideanSpace ℝ (Fin n) := z.1 - v • x.1
  have hx1 : ⟪x.1, x.1⟫ = 1 := sphereDot_self x
  have hy1 : ⟪y.1, y.1⟫ = 1 := sphereDot_self y
  have hz1 : ⟪z.1, z.1⟫ = 1 := sphereDot_self z
  have hxy : ⟪x.1, y.1⟫ = u := rfl
  have hyx : ⟪y.1, x.1⟫ = u := sphereDot_symm y x
  have hxz : ⟪x.1, z.1⟫ = v := rfl
  have hzx : ⟪z.1, x.1⟫ = v := sphereDot_symm z x
  have hyz : ⟪y.1, z.1⟫ = t := rfl
  have hyn : ⟪y_perp, y_perp⟫ = 1 - u ^ 2 := by
    simp only [y_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hx1, hy1, hxy, hyx]
    ring
  have hzn : ⟪z_perp, z_perp⟫ = 1 - v ^ 2 := by
    simp only [z_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hx1, hz1, hxz, hzx]
    ring
  have hyzn : ⟪y_perp, z_perp⟫ = t - u * v := by
    simp only [y_perp, z_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hx1, hxy, hyx, hxz, hzx, hyz]
    ring
  have hcs := real_inner_mul_inner_self_le y_perp z_perp
  rw [hyn, hzn, hyzn] at hcs
  nlinarith

/-- The compact Bachoc–Vallentin distinct-triple domain `D` of sorted triples
`(u, v, t) ∈ [-1, s]^3` with `u ≤ v ≤ t` and PSD `3 × 3` Gram matrix. -/
def BVD (s : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { p | p.1 ∈ Set.Icc (-1 : ℝ) s ∧ p.2.1 ∈ Set.Icc (-1 : ℝ) s ∧ p.2.2 ∈ Set.Icc (-1 : ℝ) s ∧
    p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧
    0 ≤ 1 + 2 * p.1 * p.2.1 * p.2.2 - p.1 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2 }

lemma isCompact_BVD (s : ℝ) : IsCompact (BVD s) := by
  have hsub : BVD s ⊆ Set.Icc (-1 : ℝ) s ×ˢ (Set.Icc (-1 : ℝ) s ×ˢ Set.Icc (-1 : ℝ) s) :=
    fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hclosed : IsClosed (BVD s) := by
    have h1 : IsClosed { p : ℝ × ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) s } :=
      isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed { p : ℝ × ℝ × ℝ | p.2.1 ∈ Set.Icc (-1 : ℝ) s } :=
      isClosed_Icc.preimage (continuous_fst.comp continuous_snd)
    have h3 : IsClosed { p : ℝ × ℝ × ℝ | p.2.2 ∈ Set.Icc (-1 : ℝ) s } :=
      isClosed_Icc.preimage (continuous_snd.comp continuous_snd)
    have h4 : IsClosed { p : ℝ × ℝ × ℝ | p.1 ≤ p.2.1 } :=
      isClosed_le continuous_fst (continuous_fst.comp continuous_snd)
    have h5 : IsClosed { p : ℝ × ℝ × ℝ | p.2.1 ≤ p.2.2 } :=
      isClosed_le (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    have hdet : Continuous (fun p : ℝ × ℝ × ℝ =>
        1 + 2 * p.1 * p.2.1 * p.2.2 - p.1 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2) := by
      have c1 : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
      have c2 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
      have c3 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
      exact (((continuous_const.add (((continuous_const.mul c1).mul c2).mul c3)).sub (c1.pow 2)).sub
        (c2.pow 2)).sub (c3.pow 2)
    have h6 : IsClosed { p : ℝ × ℝ × ℝ | 0 ≤ 1 + 2 * p.1 * p.2.1 * p.2.2 - p.1 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2 } :=
      isClosed_le continuous_const hdet
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hclosed hsub

lemma sort3_sphereDot_mem_BVD {n : ℕ} {s : ℝ} {x y z : Sphere n}
    (hxy : sphereDot x y ≤ s) (hxz : sphereDot x z ≤ s) (hyz : sphereDot y z ≤ s) :
    sort3 (sphereDot x y) (sphereDot x z) (sphereDot y z) ∈ BVD s := by
  have hm := sort3_mem_Icc
    ⟨(sphereDot_mem_Icc x y).1, hxy⟩
    ⟨(sphereDot_mem_Icc x z).1, hxz⟩
    ⟨(sphereDot_mem_Icc y z).1, hyz⟩
  have hord := sort3_ordered (sphereDot x y) (sphereDot x z) (sphereDot y z)
  have hdet := gram3_det_nonneg x y z
  have hdet_eq : 1 + 2 * (sort3 (sphereDot x y) (sphereDot x z) (sphereDot y z)).1 *
      (sort3 (sphereDot x y) (sphereDot x z) (sphereDot y z)).2.1 *
      (sort3 (sphereDot x y) (sphereDot x z) (sphereDot y z)).2.2 -
      (sort3 (sphereDot x y) (sphereDot x z) (sphereDot y z)).1 ^ 2 -
      (sort3 (sphereDot x y) (sphereDot x z) (sphereDot y z)).2.1 ^ 2 -
      (sort3 (sphereDot x y) (sphereDot x z) (sphereDot y z)).2.2 ^ 2 =
      1 + 2 * sphereDot x y * sphereDot x z * sphereDot y z -
      (sphereDot x y) ^ 2 - (sphereDot x z) ^ 2 - (sphereDot y z) ^ 2 := by
    rcases sort3_is_perm (sphereDot x y) (sphereDot x z) (sphereDot y z) with h | h | h | h | h | h <;>
      rw [h] <;> ring
  exact ⟨hm.1, hm.2.1, hm.2.2, hord.1, hord.2, hdet_eq ▸ hdet⟩

/-- Quadratic form `vᵀ M v` for a finite matrix `M`. -/
def quadForm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, v i * v j * M i j

/-- Frobenius trace inner product `⟨A, B⟩ = ∑_{i, j} A_{ij} B_{ij}` of real matrices. -/
def traceInner {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, A i j * B i j

/-- Real symmetric positive semidefiniteness for a finite matrix `M`. -/
def IsPSDMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  M.IsHermitian ∧ ∀ v : Fin m → ℝ, 0 ≤ quadForm M v

/-- The Frobenius inner product of two real PSD matrices is nonnegative (by spectral decomposition). -/
lemma traceInner_nonneg_of_psd {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsPSDMatrix A) (hB : IsPSDMatrix B) :
    0 ≤ traceInner A B := by
  let b := hA.1.eigenvectorBasis
  let ev := hA.1.eigenvalues
  have hev_nn : ∀ r : Fin m, 0 ≤ ev r := by
    intro r
    have hmul := hA.1.mulVec_eigenvectorBasis r
    have hnorm1 : ∑ i : Fin m, (b r i) ^ 2 = 1 := by
      have h := (orthonormal_iff_ite.mp b.orthonormal) r r
      simp only [↓reduceIte] at h
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [dotProduct, sq] using h
    have hquad := hA.2 (fun i => b r i)
    have hval : quadForm A (fun i => b r i) = ev r := by
      unfold quadForm
      have h1 : ∀ i, ∑ j : Fin m, b r i * b r j * A i j = b r i * (A *ᵥ ⇑(b r)) i := fun i => by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h1' : ∀ i, ∑ j : Fin m, b r i * b r j * A i j = b r i * (ev r * b r i) := fun i => by
        rw [h1 i, hmul]; simp [Pi.smul_apply, smul_eq_mul, ev, b]
      simp_rw [h1']
      have h2 : ∑ i : Fin m, b r i * (ev r * b r i) = ev r * ∑ i : Fin m, (b r i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2, hnorm1, mul_one]
    linarith
  have hA_eq : ∀ i j : Fin m, A i j = ∑ r : Fin m, ev r * b r i * b r j := by
    intro i j
    let ej : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j 1)
    have hrepr := b.sum_repr' ej
    have hinner : ∀ r : Fin m, ⟪b r, ej⟫ = b r j := fun r => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, ej, Pi.single_apply]
    have hAej : (A *ᵥ ⇑ej) i = A i j := by
      simp [Matrix.mulVec, dotProduct, ej, Pi.single_apply]
    rw [← hAej]
    have hlin : (A *ᵥ ⇑ej) i = ∑ r : Fin m, ⟪b r, ej⟫ * (A *ᵥ ⇑(b r)) i := by
      have hcoord : ∀ k : Fin m, ej k = ∑ r : Fin m, ⟪b r, ej⟫ * b r k := fun k => by
        have := congr_fun (congr_arg WithLp.ofLp hrepr) k
        simpa [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using this.symm
      simp only [Matrix.mulVec, dotProduct]
      simp_rw [hcoord, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlin]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hinner r, hA.1.mulVec_eigenvectorBasis r]
    simp only [Pi.smul_apply, smul_eq_mul, ev, b]
    ring
  have htr : traceInner A B = ∑ r : Fin m, ev r * quadForm B (fun i => b r i) := by
    unfold traceInner quadForm
    simp_rw [hA_eq, Finset.sum_mul]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [htr]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hev_nn r) (hB.2 (fun i => b r i))

/-! ### Part 2: Bachoc–Vallentin primal (§4, p. 12) and dual (Theorem 4.2, p. 13) -/

/-- Primal feasibility in Bachoc–Vallentin's degree-`d` three-point SDP [BV, §4, p. 12].
`x0` is finitely supported on `[-1, s]` (representing `D_0 = {(t, t, 1)}`) and `xD` is
finitely supported on `BVD s`. -/
def BVPrimalFeasible (s : ℝ) (d : ℕ) (P : ℕ → ℝ → ℝ)
    (S : ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (x0 : Set.Icc (-1 : ℝ) s →₀ ℝ) (xD : BVD s →₀ ℝ) : Prop :=
  (∀ u, 0 ≤ x0 u) ∧
  (∀ p, 0 ≤ xD p) ∧
  -- Extra 2×2 PSD constraint: [[1, m0/3], [m0/3, m0/3 + mD]] ⪰ 0.
  (∀ a b' : ℝ, 0 ≤ a ^ 2 + 2 * a * b' * ((1 / 3 : ℝ) * x0.sum fun _ c => c) +
    b' ^ 2 * ((1 / 3 : ℝ) * (x0.sum fun _ c => c) + (xD.sum fun _ c => c))) ∧
  -- Gegenbauer pair constraints for 1 ≤ j ≤ d: 3 + ∑_{D_0} x0(u) P_j(u) ≥ 0.
  (∀ j : Fin d, 0 ≤ 3 + x0.sum fun u c => c * P (j.1 + 1) u.1) ∧
  -- Symmetrized 3-point matrix PSD constraints for 0 ≤ k ≤ d.
  (∀ k : Fin (d + 1), ∀ v : Fin (d - k.1 + 1) → ℝ,
    0 ≤ quadForm (S k (1, 1, 1)) v +
      (x0.sum fun u c => c * quadForm (S k (u.1, u.1, 1)) v) +
      (xD.sum fun p c => c * quadForm (S k p.1) v))

/-- Bachoc–Vallentin degree-`d` primal supremum [BV, §4, p. 12]. -/
noncomputable def bvPrimalVal (s : ℝ) (d : ℕ) (P : ℕ → ℝ → ℝ)
    (S : ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ) : ℝ :=
  sSup { v : ℝ | ∃ x0 xD, BVPrimalFeasible s d P S x0 xD ∧
    v = 1 + (1 / 3 : ℝ) * (x0.sum fun _ c => c) }

/-- Dual feasibility in Bachoc–Vallentin's Theorem 4.2 [BV, p. 13]. -/
def BVDualFeasible (s : ℝ) (d : ℕ) (P : ℕ → ℝ → ℝ)
    (S : ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (a : Fin d → ℝ) (b11 b12 b22 : ℝ)
    (F : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ) : Prop :=
  (∀ j : Fin d, 0 ≤ a j) ∧
  (∀ r t : ℝ, 0 ≤ b11 * r ^ 2 + 2 * b12 * r * t + b22 * t ^ 2) ∧
  (∀ k : Fin (d + 1), IsPSDMatrix (F k)) ∧
  (∀ u ∈ Set.Icc (-1 : ℝ) s,
    (∑ j : Fin d, a j * P (j.1 + 1) u) + 2 * b12 + b22 +
      3 * (∑ k : Fin (d + 1), traceInner (F k) (S k (u, u, 1))) ≤ -1) ∧
  (∀ p ∈ BVD s,
    b22 + (∑ k : Fin (d + 1), traceInner (F k) (S k p)) ≤ 0)

/-- Bachoc–Vallentin degree-`d` dual infimum [BV, Theorem 4.2, p. 13]. -/
noncomputable def bvDualVal (s : ℝ) (d : ℕ) (P : ℕ → ℝ → ℝ)
    (S : ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ) : ℝ :=
  sInf { v : ℝ | ∃ a b11 b12 b22 F, BVDualFeasible s d P S a b11 b12 b22 F ∧
    v = 1 + (∑ j : Fin d, a j) + b11 + ∑ k : Fin (d + 1), traceInner (F k) (S k (1, 1, 1)) }

/-! ### Part 3: Weak duality and Delsarte upper bound -/

/-- Pairwise weak duality between any feasible primal `(x0, xD)` and any feasible dual
`(a, b11, b12, b22, F)` in Bachoc–Vallentin §4 / Theorem 4.2. -/
theorem bv_pairwise_duality {s : ℝ} {d : ℕ} {P : ℕ → ℝ → ℝ}
    {S : ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ}
    (hS_herm : ∀ k p, (S k p).IsHermitian)
    {x0 : Set.Icc (-1 : ℝ) s →₀ ℝ} {xD : BVD s →₀ ℝ}
    (hprimal : BVPrimalFeasible s d P S x0 xD)
    {a : Fin d → ℝ} {b11 b12 b22 : ℝ}
    {F : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ}
    (hdual : BVDualFeasible s d P S a b11 b12 b22 F) :
    1 + (1 / 3 : ℝ) * (x0.sum fun _ c => c) ≤
      1 + (∑ j : Fin d, a j) + b11 + ∑ k : Fin (d + 1), traceInner (F k) (S k (1, 1, 1)) := by
  obtain ⟨hx0_nn, hxD_nn, h2x2, hpair, hmat⟩ := hprimal
  obtain ⟨ha_nn, hB_psd, hF_psd, hD0, hD⟩ := hdual
  set m0 : ℝ := x0.sum fun _ c => c
  set mD : ℝ := xD.sum fun _ c => c
  -- 1. Pairing 2×2 PSD matrices B and M gives 0 ≤ b11 + 2 b12 (m0/3) + b22 (m0/3 + mD).
  have hB_pair : 0 ≤ b11 + 2 * b12 * ((1 / 3 : ℝ) * m0) + b22 * ((1 / 3 : ℝ) * m0 + mD) := by
    let Bmat : Matrix (Fin 2) (Fin 2) ℝ := !![b11, b12; b12, b22]
    let Mmat : Matrix (Fin 2) (Fin 2) ℝ := !![1, (1 / 3 : ℝ) * m0; (1 / 3 : ℝ) * m0, (1 / 3 : ℝ) * m0 + mD]
    have hB_is : IsPSDMatrix Bmat := by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Bmat], fun v => ?_⟩
      have := hB_psd (v 0) (v 1)
      have heq : quadForm Bmat v = b11 * (v 0) ^ 2 + 2 * b12 * (v 0) * (v 1) + b22 * (v 1) ^ 2 := by
        unfold quadForm; simp [Fin.sum_univ_two, Bmat]; ring
      linarith
    have hM_is : IsPSDMatrix Mmat := by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Mmat], fun v => ?_⟩
      have := h2x2 (v 0) (v 1)
      have heq : quadForm Mmat v = (v 0) ^ 2 + 2 * (v 0) * (v 1) * ((1 / 3 : ℝ) * m0) +
          (v 1) ^ 2 * ((1 / 3 : ℝ) * m0 + mD) := by
        unfold quadForm; simp [Fin.sum_univ_two, Mmat]; ring
      linarith
    have htr := traceInner_nonneg_of_psd hB_is hM_is
    have htr_eq : traceInner Bmat Mmat =
        b11 + 2 * b12 * ((1 / 3 : ℝ) * m0) + b22 * ((1 / 3 : ℝ) * m0 + mD) := by
      unfold traceInner; simp [Fin.sum_univ_two, Bmat, Mmat]; ring
    linarith
  -- 2. Pairing a_j / 3 with pair constraints: 0 ≤ ∑ a_j + (1/3) ∑_{u} x0(u) ∑_j a_j P_{j+1}(u).
  have ha_pair : 0 ≤ (∑ j : Fin d, a j) +
      (1 / 3 : ℝ) * (x0.sum fun u c => c * ∑ j : Fin d, a j * P (j.1 + 1) u.1) := by
    have h1 : 0 ≤ ∑ j : Fin d, (a j / 3) * (3 + x0.sum fun u c => c * P (j.1 + 1) u.1) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (ha_nn j) (by norm_num)) (hpair j)
    have hrew : (∑ j : Fin d, (a j / 3) * (3 + x0.sum fun u c => c * P (j.1 + 1) u.1)) =
        (∑ j : Fin d, a j) +
          (1 / 3 : ℝ) * (x0.sum fun u c => c * ∑ j : Fin d, a j * P (j.1 + 1) u.1) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hfirst : ∑ j : Fin d, (a j / 3) * 3 = ∑ j : Fin d, a j :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hfirst]; congr 1
      unfold Finsupp.sum
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- 3. Pairing F_k with primal matrix blocks:
  have hF_pair : 0 ≤ (∑ k : Fin (d + 1), traceInner (F k) (S k (1, 1, 1))) +
      (x0.sum fun u c => c * ∑ k : Fin (d + 1), traceInner (F k) (S k (u.1, u.1, 1))) +
      (xD.sum fun p c => c * ∑ k : Fin (d + 1), traceInner (F k) (S k p.1)) := by
    have h_each : ∀ k : Fin (d + 1),
        0 ≤ traceInner (F k) (S k (1, 1, 1)) +
          (x0.sum fun u c => c * traceInner (F k) (S k (u.1, u.1, 1))) +
          (xD.sum fun p c => c * traceInner (F k) (S k p.1)) := by
      intro k
      let Mk : Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ :=
        S k (1, 1, 1) + (x0.sum fun u c => c • S k (u.1, u.1, 1)) +
          (xD.sum fun p c => c • S k p.1)
      have hMk_psd : IsPSDMatrix Mk := by
        refine ⟨?_, fun v => ?_⟩
        · ext i j
          simp only [Mk, Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply,
            Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          have h1 := congr_fun (congr_fun (hS_herm k (1, 1, 1)) j) i
          simp only [Matrix.conjTranspose_apply, star_trivial] at h1
          rw [h1]; congr 1; congr 1
          · refine Finset.sum_congr rfl fun u _ => ?_
            have hu := congr_fun (congr_fun (hS_herm k (u.1, u.1, 1)) j) i
            simp only [Matrix.conjTranspose_apply, star_trivial] at hu
            rw [hu]
          · refine Finset.sum_congr rfl fun p _ => ?_
            have hp := congr_fun (congr_fun (hS_herm k p.1) j) i
            simp only [Matrix.conjTranspose_apply, star_trivial] at hp
            rw [hp]
        · have hq : quadForm Mk v = quadForm (S k (1, 1, 1)) v +
              (x0.sum fun u c => c * quadForm (S k (u.1, u.1, 1)) v) +
              (xD.sum fun p c => c * quadForm (S k p.1) v) := by
            dsimp only [Mk]
            unfold quadForm Finsupp.sum
            simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              mul_add, Finset.sum_add_distrib]
            congr 1; congr 1
            · simp_rw [Finset.mul_sum]
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by ring
            · simp_rw [Finset.mul_sum]
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by ring
          rw [hq]; exact hmat k v
      have htr := traceInner_nonneg_of_psd (hF_psd k) hMk_psd
      have htr_eq : traceInner (F k) Mk = traceInner (F k) (S k (1, 1, 1)) +
          (x0.sum fun u c => c * traceInner (F k) (S k (u.1, u.1, 1))) +
          (xD.sum fun p c => c * traceInner (F k) (S k p.1)) := by
        dsimp only [Mk]
        unfold traceInner Finsupp.sum
        simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          mul_add, Finset.sum_add_distrib]
        congr 1; congr 1
        · simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
        · simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hsum := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (d + 1)))) fun k _ => h_each k
    have hrew : (∑ k : Fin (d + 1), (traceInner (F k) (S k (1, 1, 1)) +
          (x0.sum fun u c => c * traceInner (F k) (S k (u.1, u.1, 1))) +
          (xD.sum fun p c => c * traceInner (F k) (S k p.1)))) =
        (∑ k : Fin (d + 1), traceInner (F k) (S k (1, 1, 1))) +
        (x0.sum fun u c => c * ∑ k : Fin (d + 1), traceInner (F k) (S k (u.1, u.1, 1))) +
        (xD.sum fun p c => c * ∑ k : Fin (d + 1), traceInner (F k) (S k p.1)) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1; congr 1
      · unfold Finsupp.sum; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      · unfold Finsupp.sum; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    linarith
  -- 4. Combine with dual inequalities hD0 and hD.
  have hD0_sum : (1 / 3 : ℝ) * (x0.sum fun u c => c * ∑ j : Fin d, a j * P (j.1 + 1) u.1) +
      2 * b12 * ((1 / 3 : ℝ) * m0) + b22 * ((1 / 3 : ℝ) * m0) +
      (x0.sum fun u c => c * ∑ k : Fin (d + 1), traceInner (F k) (S k (u.1, u.1, 1))) ≤
      -(1 / 3 : ℝ) * m0 := by
    have hrew : (1 / 3 : ℝ) * (x0.sum fun u c => c * ∑ j : Fin d, a j * P (j.1 + 1) u.1) +
        2 * b12 * ((1 / 3 : ℝ) * m0) + b22 * ((1 / 3 : ℝ) * m0) +
        (x0.sum fun u c => c * ∑ k : Fin (d + 1), traceInner (F k) (S k (u.1, u.1, 1))) =
        (1 / 3 : ℝ) * (x0.sum fun u c => c * ((∑ j : Fin d, a j * P (j.1 + 1) u.1) +
          2 * b12 + b22 + 3 * ∑ k : Fin (d + 1), traceInner (F k) (S k (u.1, u.1, 1)))) := by
      dsimp only [m0]; unfold Finsupp.sum
      have ht1 : (1 / 3 : ℝ) * ∑ u ∈ x0.support, x0 u * ∑ j : Fin d, a j * P (j.1 + 1) u.1 =
          ∑ u ∈ x0.support, (1 / 3 : ℝ) * (x0 u * ∑ j : Fin d, a j * P (j.1 + 1) u.1) :=
        Finset.mul_sum _ _ _
      have ht2 : 2 * b12 * ((1 / 3 : ℝ) * ∑ u ∈ x0.support, x0 u) =
          ∑ u ∈ x0.support, 2 * b12 * ((1 / 3 : ℝ) * x0 u) := by
        rw [Finset.mul_sum, Finset.mul_sum]
      have ht3 : b22 * ((1 / 3 : ℝ) * ∑ u ∈ x0.support, x0 u) =
          ∑ u ∈ x0.support, b22 * ((1 / 3 : ℝ) * x0 u) := by
        rw [Finset.mul_sum, Finset.mul_sum]
      have ht4 : (1 / 3 : ℝ) * ∑ u ∈ x0.support, x0 u * ((∑ j : Fin d, a j * P (j.1 + 1) u.1) +
            2 * b12 + b22 + 3 * ∑ k : Fin (d + 1), traceInner (F k) (S k (u.1, u.1, 1))) =
          ∑ u ∈ x0.support, (1 / 3 : ℝ) * (x0 u * ((∑ j : Fin d, a j * P (j.1 + 1) u.1) +
            2 * b12 + b22 + 3 * ∑ k : Fin (d + 1), traceInner (F k) (S k (u.1, u.1, 1)))) :=
        Finset.mul_sum _ _ _
      rw [ht1, ht2, ht3, ht4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hrew]
    have hle : (x0.sum fun u c => c * ((∑ j : Fin d, a j * P (j.1 + 1) u.1) +
          2 * b12 + b22 + 3 * ∑ k : Fin (d + 1), traceInner (F k) (S k (u.1, u.1, 1)))) ≤
        x0.sum fun _ c => c * (-1) := by
      unfold Finsupp.sum
      exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hD0 u.1 u.2) (hx0_nn u)
    have hneg : (x0.sum fun _ c => c * (-1)) = -m0 := by
      dsimp only [m0]; unfold Finsupp.sum
      simp [mul_neg, Finset.sum_neg_distrib]
    linarith
  have hD_sum : b22 * mD +
      (xD.sum fun p c => c * ∑ k : Fin (d + 1), traceInner (F k) (S k p.1)) ≤ 0 := by
    have hrew : b22 * mD + (xD.sum fun p c => c * ∑ k : Fin (d + 1), traceInner (F k) (S k p.1)) =
        xD.sum fun p c => c * (b22 + ∑ k : Fin (d + 1), traceInner (F k) (S k p.1)) := by
      dsimp only [mD]; unfold Finsupp.sum
      rw [show b22 * ∑ p ∈ xD.support, xD p = ∑ p ∈ xD.support, b22 * xD p from Finset.mul_sum _ _ _,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew]
    unfold Finsupp.sum
    exact Finset.sum_nonpos fun p _ => mul_nonpos_of_nonneg_of_nonpos (hxD_nn p) (hD p.1 p.2)
  linarith

/-- Weak duality between Bachoc–Vallentin §4 primal and Theorem 4.2 dual. -/
theorem bv_weak_duality {s : ℝ} {d : ℕ} {P : ℕ → ℝ → ℝ}
    {S : ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ}
    (hS_herm : ∀ k p, (S k p).IsHermitian)
    (h_primal_ne : { v : ℝ | ∃ x0 xD, BVPrimalFeasible s d P S x0 xD ∧
      v = 1 + (1 / 3 : ℝ) * (x0.sum fun _ c => c) }.Nonempty)
    (h_dual_ne : { v : ℝ | ∃ a b11 b12 b22 F, BVDualFeasible s d P S a b11 b12 b22 F ∧
      v = 1 + (∑ j : Fin d, a j) + b11 + ∑ k : Fin (d + 1), traceInner (F k) (S k (1, 1, 1)) }.Nonempty) :
    bvPrimalVal s d P S ≤ bvDualVal s d P S := by
  refine csSup_le h_primal_ne ?_
  rintro _ ⟨x0, xD, hp, rfl⟩
  refine le_csInf h_dual_ne ?_
  rintro _ ⟨a, b11, b12, b22, F, hd, rfl⟩
  exact bv_pairwise_duality hS_herm hp hd

/-- Any feasible Delsarte polynomial of degree `d` yields a feasible Bachoc–Vallentin
Theorem 4.2 dual solution of degree `d` with the same objective `g(1)` (Section 4, lines 272–274). -/
theorem bv_dual_feasible_of_delsartePoly {s : ℝ} {P : ℕ → ℝ → ℝ}
    (hP0 : ∀ t, P 0 t = 1)
    {d : ℕ} {a : ℕ → ℝ} (ha : IsDelsartePoly s P d a)
    (S : ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ) :
    ∃ a' b11 b12 b22 F, BVDualFeasible s d P S a' b11 b12 b22 F ∧
      1 + (∑ j : Fin d, a' j) + b11 + ∑ k : Fin (d + 1), traceInner (F k) (S k (1, 1, 1)) =
        ∑ j ∈ Finset.range (d + 1), a j := by
  obtain ⟨ha0, ha_nn, _, ha_le⟩ := ha
  let a' : Fin d → ℝ := fun j => a (j.1 + 1)
  let F0 : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ := fun _ => 0
  refine ⟨a', 0, 0, 0, F0, ?_, ?_⟩
  · refine ⟨fun j => ha_nn (j.1 + 1), fun _ _ => by ring_nf; exact le_refl 0,
      fun k => ⟨by ext i j; simp [F0], fun v => by simp [quadForm, F0]⟩, fun u hu => ?_,
      fun _ _ => by simp [traceInner, F0]⟩
    have htr0 : ∀ k : Fin (d + 1), traceInner (F0 k) (S k (u, u, 1)) = 0 := fun k => by
      simp [traceInner, F0]
    simp_rw [htr0, Finset.sum_const_zero, mul_zero, add_zero]
    have hsum_eq : ∑ j : Fin d, a' j * P (j.1 + 1) u =
        (∑ j ∈ Finset.range (d + 1), a j * P j u) - 1 := by
      rw [Finset.sum_range_succ', ha0, hP0 u, mul_one, ← Fin.sum_univ_eq_sum_range]
      dsimp only [a']; ring
    rw [hsum_eq]; linarith [ha_le u hu]
  · have htr0 : ∀ k : Fin (d + 1), traceInner (F0 k) (S k (1, 1, 1)) = 0 := fun k => by
      simp [traceInner, F0]
    simp_rw [htr0, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_range_succ', ha0, ← Fin.sum_univ_eq_sum_range]
    dsimp only [a']; ring

theorem bv_dual_le_delsartePoly_deg {s : ℝ} {P : ℕ → ℝ → ℝ}
    (hP0 : ∀ t, P 0 t = 1)
    {d : ℕ} {a : ℕ → ℝ} (ha : IsDelsartePoly s P d a)
    (S : ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (h_dual_bdd : BddBelow { v : ℝ | ∃ a' b11 b12 b22 F, BVDualFeasible s d P S a' b11 b12 b22 F ∧
      v = 1 + (∑ j : Fin d, a' j) + b11 + ∑ k : Fin (d + 1), traceInner (F k) (S k (1, 1, 1)) }) :
    bvDualVal s d P S ≤ ∑ j ∈ Finset.range (d + 1), a j := by
  obtain ⟨a', b11, b12, b22, F, hfeas, hobj⟩ := bv_dual_feasible_of_delsartePoly hP0 ha S
  rw [← hobj]
  exact csInf_le h_dual_bdd ⟨a', b11, b12, b22, F, hfeas, rfl⟩

/-! ### Part 4: Product-measure feasibility for Bachoc–Vallentin at EVERY degree `d` -/

/-- **Bachoc–Vallentin three-point primal lower bound** (Section 4, lines 242–271):
given a pair density `b` with `L * ρ * C ≤ 1`, `∫ b dν = 1`, `|∫ b P_j dν| ≤ ρ` (`j ≥ 1`),
and `‖T_b - J‖ ≤ ρ`, for EVERY degree `d` and Bachoc–Vallentin symmetrized blocks `S_k`
(averaged over `S_3` from unsymmetrized blocks `Y_k` satisfying BV Theorems 3.1–3.2 Gram
factorization `Y_k(x⬝y, x⬝z, y⬝z) = E(y) E(z)ᵀ`), there exist finitely supported nonnegative
`x0` on `[-1, s]` and `xD` on `BVD s` that are feasible in `BVPrimalFeasible` with objective
`1 + L`. -/
theorem bv_product_feasible {n : ℕ} {s : ℝ} (hs1 : -1 ≤ s)
    (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (hν_supp : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {L ρ C : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hsmall0 : L * ρ ≤ 1) (hsmall1 : L * ρ * C ≤ 1)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_bounds : ∀ t, 0 ≤ b t ∧ b t ≤ C)
    (hb_gt : ∀ t > s, b t = 0) (hb_int1 : ∫ t, b t ∂ν = 1)
    (hb_bd : ∃ M, ∀ t, |b t| ≤ M)
    (hspec : ‖kernelOp μ hlaw b hb_meas hb_bd - constProj μ hlaw‖ ≤ ρ)
    (P : ℕ → ℝ → ℝ) (hP_cont : ∀ j, Continuous (P j))
    (h_pair_orth : ∀ j ≥ 1, |∫ t, b t * P j t ∂ν| ≤ ρ)
    (d : ℕ)
    (S Y : ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (hS_cont : ∀ k, Continuous (S k))
    (hY_cont : ∀ k, Continuous (Y k))
    (hS_sym : ∀ k u v t,
      S k (u, v, t) = (1 / 6 : ℝ) •
        (Y k (u, v, t) + Y k (u, t, v) + Y k (v, u, t) +
         Y k (v, t, u) + Y k (t, u, v) + Y k (t, v, u)))
    (hS_perm : ∀ k u v t, S k (sort3 u v t) = S k (u, v, t))
    -- Bachoc–Vallentin Theorems 3.1–3.2: for each pole x and block k, Y_k(x⬝y, x⬝z, y⬝z) = E(y) E(z)ᵀ.
    (hY_gram : ∀ (x : Sphere n) (k : Fin (d + 1)),
      ∃ (r : ℕ) (E : Sphere n → Matrix (Fin (d - k.1 + 1)) (Fin r) ℝ),
        Continuous E ∧
        ∀ y z : Sphere n, Y k (sphereDot x y, sphereDot x z, sphereDot y z) = E y * (E z)ᵀ) :
    ∃ x0 xD, BVPrimalFeasible s d P S x0 xD ∧ 1 + (1 / 3 : ℝ) * (x0.sum fun _ c => c) = 1 + L := by
  have hb0 : ∀ t, 0 ≤ b t := fun t => (hb_bounds t).1
  have hbC : ∀ t, b t ≤ C := fun t => (hb_bounds t).2
  -- Step 1: Define the continuous measures σ0 on [-1, s] (mass 3L) and σD on BVD s (mass Z).
  let p0_def : Set.Icc (-1 : ℝ) s := ⟨-1, ⟨le_refl _, hs1⟩⟩
  let clamp0 : ℝ → Set.Icc (-1 : ℝ) s := fun t =>
    if ht : t ∈ Set.Icc (-1 : ℝ) s then ⟨t, ht⟩ else p0_def
  have hclamp0_meas : Measurable clamp0 := by
    have hval : (fun t => (clamp0 t).1) = fun t => if t ∈ Set.Icc (-1 : ℝ) s then t else -1 := by
      ext t; dsimp only [clamp0]; split_ifs <;> rfl
    exact Measurable.subtype_mk
      (hval ▸ Measurable.ite (measurableSet_Icc (a := (-1 : ℝ)) (b := s)) measurable_id measurable_const)
  let ν_b : Measure ℝ := ν.withDensity (fun t => ENNReal.ofReal (3 * L * b t))
  have hν_b_fin : IsFiniteMeasure ν_b := by
    constructor
    dsimp only [ν_b]
    rw [withDensity_apply _ MeasurableSet.univ]
    calc ∫⁻ t in Set.univ, ENNReal.ofReal (3 * L * b t) ∂ν
        ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal (3 * L * C) ∂ν :=
          setLIntegral_mono' MeasurableSet.univ fun t _ =>
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hbC t) (by positivity))
      _ = ENNReal.ofReal (3 * L * C) * ν Set.univ := setLIntegral_const Set.univ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let σ0 : Measure (Set.Icc (-1 : ℝ) s) := ν_b.map clamp0
  have hσ0_fin : IsFiniteMeasure σ0 := Measure.isFiniteMeasure_map ν_b clamp0
  have hσ0_int : ∀ (g : Set.Icc (-1 : ℝ) s → ℝ), Continuous g →
      ∫ u, g u ∂σ0 = 3 * L * ∫ t, b t * g (clamp0 t) ∂ν := by
    intro g hg
    rw [integral_map hclamp0_meas.aemeasurable hg.aestronglyMeasurable]
    dsimp only [ν_b]
    rw [integral_withDensity_eq_integral_toReal_smul]
    · rw [← integral_const_mul]
      congr 1; ext t
      rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) hL) (hb0 t)), smul_eq_mul]; ring
    · exact (measurable_const.mul hb_meas).ennreal_ofReal
    · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hσ0_int_ext : ∀ (g : ℝ → ℝ), Continuous g →
      ∫ u : Set.Icc (-1 : ℝ) s, g u.1 ∂σ0 = 3 * L * ∫ t, b t * g t ∂ν := by
    intro g hg
    rw [hσ0_int (fun u => g u.1) (hg.comp continuous_subtype_val)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hν_supp] with t ht
    by_cases hts : t ≤ s
    · rw [show (clamp0 t).1 = t by simp [clamp0, ht.1, hts]]
    · rw [hb_gt t (lt_of_not_ge hts), zero_mul, zero_mul]
  have hσ0_mass : (σ0 Set.univ).toReal = 3 * L := by
    have h1 : (σ0 Set.univ).toReal = ∫ _ : Set.Icc (-1 : ℝ) s, (1 : ℝ) ∂σ0 := by simp [Measure.real]
    rw [h1, hσ0_int_ext (fun _ => 1) continuous_const]
    simp [hb_int1]
  -- Now define σD on BVD s from L^2 * b(x⬝y) b(x⬝z) b(y⬝z) dμ^3.
  let μ3 : Measure (Sphere n × Sphere n × Sphere n) := μ.prod (μ.prod μ)
  let w3 : Sphere n × Sphere n × Sphere n → ℝ := fun p =>
    b (sphereDot p.1 p.2.1) * b (sphereDot p.1 p.2.2) * b (sphereDot p.2.1 p.2.2)
  have hw3_meas : Measurable w3 :=
    ((hb_meas.comp (continuous_sphereDot.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).measurable).mul
     (hb_meas.comp (continuous_sphereDot.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).measurable)).mul
     (hb_meas.comp (continuous_sphereDot.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))).measurable)
  have hw3_bd : ∀ p, 0 ≤ w3 p ∧ w3 p ≤ C ^ 3 := fun p =>
    ⟨mul_nonneg (mul_nonneg (hb0 _) (hb0 _)) (hb0 _), by
      have h1 := mul_le_mul (hbC (sphereDot p.1 p.2.1)) (hbC (sphereDot p.1 p.2.2)) (hb0 _) hC
      have h2 := mul_le_mul h1 (hbC (sphereDot p.2.1 p.2.2)) (hb0 _) (by positivity)
      linarith [show C * C * C = C ^ 3 by ring]⟩
  let μ3_w : Measure (Sphere n × Sphere n × Sphere n) :=
    μ3.withDensity (fun p => ENNReal.ofReal (L ^ 2 * w3 p))
  have hμ3_w_fin : IsFiniteMeasure μ3_w := by
    constructor
    dsimp only [μ3_w]
    rw [withDensity_apply _ MeasurableSet.univ]
    calc ∫⁻ p in Set.univ, ENNReal.ofReal (L ^ 2 * w3 p) ∂μ3
        ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal (L ^ 2 * C ^ 3) ∂μ3 :=
          setLIntegral_mono' MeasurableSet.univ fun p _ =>
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hw3_bd p).2 (sq_nonneg L))
      _ = ENNReal.ofReal (L ^ 2 * C ^ 3) * μ3 Set.univ := setLIntegral_const Set.univ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  -- Helper to preserve beta-reduced function sums for `integral_add`.
  have int_add : ∀ {f g : Sphere n → ℝ}, Integrable f μ → Integrable g μ →
      Integrable (fun x => f x + g x) μ := fun hf hg => hf.add hg
  -- Note: BVD s is nonempty if μ3_w is nonzero; if BVD s is empty, then w3 = 0 everywhere and Z = 0!
  by_cases hBVD_ne : (BVD s).Nonempty
  · classical
    obtain ⟨pD_def, hpD_def⟩ := hBVD_ne
    let map3 : Sphere n × Sphere n × Sphere n → ℝ × ℝ × ℝ := fun p =>
      sort3 (sphereDot p.1 p.2.1) (sphereDot p.1 p.2.2) (sphereDot p.2.1 p.2.2)
    have hmap3_cont : Continuous map3 :=
      continuous_sort3.comp
        ((continuous_sphereDot.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
         ((continuous_sphereDot.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
          (continuous_sphereDot.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))))
    let clampD : Sphere n × Sphere n × Sphere n → BVD s := fun p =>
      if h : map3 p ∈ BVD s then ⟨map3 p, h⟩ else ⟨pD_def, hpD_def⟩
    have hclampD_meas' : Measurable clampD := by
      have hval : (fun p => (clampD p).1) = fun p => if map3 p ∈ BVD s then map3 p else pD_def := by
        funext p; dsimp only [clampD]; split_ifs <;> rfl
      exact Measurable.subtype_mk (hval ▸ Measurable.ite
        ((isCompact_BVD s).isClosed.preimage hmap3_cont).measurableSet
        hmap3_cont.measurable measurable_const)
    let σD : Measure (BVD s) := μ3_w.map clampD
    have hσD_fin : IsFiniteMeasure σD := Measure.isFiniteMeasure_map μ3_w clampD
    have hσD_int_ext : ∀ (g : ℝ × ℝ × ℝ → ℝ), Continuous g →
        ∫ p : BVD s, g p.1 ∂σD = L ^ 2 * ∫ p, w3 p * g (map3 p) ∂μ3 := by
      intro g hg
      have hgc : Continuous (fun p : BVD s => g p.1) := hg.comp continuous_subtype_val
      dsimp only [σD]
      rw [integral_map hclampD_meas'.aemeasurable hgc.aestronglyMeasurable]
      dsimp only [μ3_w]
      rw [integral_withDensity_eq_integral_toReal_smul]
      · rw [← integral_const_mul]
        congr 1; ext p
        rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg L) (hw3_bd p).1), smul_eq_mul]
        by_cases hm : map3 p ∈ BVD s
        · simp [clampD, hm]; ring
        · have hw0 : w3 p = 0 := by
            by_contra hne
            have h1 : sphereDot p.1 p.2.1 ≤ s := by
              by_contra hgt; exact hne (by simp [w3, hb_gt _ (lt_of_not_ge hgt)])
            have h2 : sphereDot p.1 p.2.2 ≤ s := by
              by_contra hgt; exact hne (by simp [w3, hb_gt _ (lt_of_not_ge hgt)])
            have h3 : sphereDot p.2.1 p.2.2 ≤ s := by
              by_contra hgt; exact hne (by simp [w3, hb_gt _ (lt_of_not_ge hgt)])
            exact hm (sort3_sphereDot_mem_BVD h1 h2 h3)
          simp [hw0]
      · exact (measurable_const.mul hw3_meas).ennreal_ofReal
      · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    set Z : ℝ := (σD Set.univ).toReal
    have hZ_eq : Z = L ^ 2 * ∫ x, ∫ y, ∫ z,
        b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) ∂μ ∂μ ∂μ := by
      have h1 : Z = ∫ _ : BVD s, (1 : ℝ) ∂σD := by simp [Z, Measure.real]
      rw [h1, hσD_int_ext (fun _ => 1) continuous_const]
      simp_rw [mul_one]
      have hint3 : Integrable w3 μ3 :=
        Integrable.of_bound hw3_meas.aestronglyMeasurable (C ^ 3)
          (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hw3_bd p).1]; exact (hw3_bd p).2)
      rw [integral_prod _ hint3]
      congr 1; congr 1; ext x
      have hint2 : Integrable (fun q : Sphere n × Sphere n =>
          b (sphereDot x q.1) * b (sphereDot x q.2) * b (sphereDot q.1 q.2)) (μ.prod μ) :=
        Integrable.of_bound
          (((hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_fst)).measurable).mul
            (hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_snd)).measurable)).mul
            (hb_meas.comp continuous_sphereDot.measurable)).aestronglyMeasurable
          (C ^ 3) (Filter.Eventually.of_forall fun q => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hw3_bd (x, q)).1]; exact (hw3_bd (x, q)).2)
      exact integral_prod _ hint2
    -- Step 2: Verify the 2×2 PSD constraint on (σ0, σD) by integrating anchored_rank_one_nonneg at Q = ![x].
    have h2x2_cont : ∀ a b' : ℝ, 0 ≤ a ^ 2 + 2 * a * b' * L + b' ^ 2 * (L + Z) := by
      intro a b'
      let f : Slot n → ℝ := Sum.elim (fun _ => a - b') (fun _ => b')
      have hanch_x : ∀ x : Sphere n, 0 ≤ anchoredFunctional μ L b ![x] (fun p => f p.1 * f p.2) := fun x =>
        anchored_rank_one_nonneg μ hlaw hL hρ hC (by simpa using hsmall1)
          hb_meas hb_bounds hb_bd hspec ![x] f measurable_const ⟨|b'|, fun _ => le_refl _⟩
      have heval_x : ∀ x : Sphere n,
          anchoredFunctional μ L b ![x] (fun p => f p.1 * f p.2) =
            a ^ 2 + 2 * a * b' * L * (∫ y, b (sphereDot x y) ∂μ) +
            L * b' ^ 2 * (∫ y, b (sphereDot x y) ∂μ) +
            L ^ 2 * b' ^ 2 * (∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) ∂μ ∂μ) := by
        intro x
        unfold anchoredFunctional
        simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
        have ha_sum : ∑ u : IdxSlot 1, f (Sum.map id ![x] u) = a := by
          rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_one]
          simp [f]
        have hs1 : (∑ u : IdxSlot 1, ∑ v : IdxSlot 1, f (Sum.map id ![x] u) * f (Sum.map id ![x] v)) = a ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ha_sum, sq]
        have hs2 : ∫ y, b (sphereDot x y) * (∑ v : IdxSlot 1, f (Sum.inr y) * f (Sum.map id ![x] v)) ∂μ =
            a * b' * ∫ y, b (sphereDot x y) ∂μ := by
          have : (fun y => b (sphereDot x y) * (∑ v : IdxSlot 1, f (Sum.inr y) * f (Sum.map id ![x] v))) =
              fun y => (a * b') * b (sphereDot x y) := by
            ext y; simp_rw [← Finset.mul_sum, ha_sum]; simp [f]; ring
          rw [this, integral_const_mul]
        have hs3 : ∫ y, b (sphereDot x y) * (∑ u : IdxSlot 1, f (Sum.map id ![x] u) * f (Sum.inr y)) ∂μ =
            a * b' * ∫ y, b (sphereDot x y) ∂μ := by
          have : (fun y => b (sphereDot x y) * (∑ u : IdxSlot 1, f (Sum.map id ![x] u) * f (Sum.inr y))) =
              fun y => (a * b') * b (sphereDot x y) := by
            ext y; simp_rw [← Finset.sum_mul, ha_sum]; simp [f]; ring
          rw [this, integral_const_mul]
        have hs4 : ∫ y, b (sphereDot x y) * (f (Sum.inr y) * f (Sum.inr y)) ∂μ =
            b' ^ 2 * ∫ y, b (sphereDot x y) ∂μ := by
          have : (fun y => b (sphereDot x y) * (f (Sum.inr y) * f (Sum.inr y))) =
              fun y => b' ^ 2 * b (sphereDot x y) := by ext y; simp [f, sq]; ring
          rw [this, integral_const_mul]
        have hs5 : (∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
              (f (Sum.inr y) * f (Sum.inr z)) ∂μ ∂μ) =
            b' ^ 2 * ∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) ∂μ ∂μ := by
          have : ∀ y z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
              (f (Sum.inr y) * f (Sum.inr z)) =
              b' ^ 2 * (b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z)) := fun y z => by
            simp [f, sq]; ring
          simp_rw [this, integral_const_mul]
        rw [hs1, hs2, hs3, hs4, hs5]; ring
      have hint_b : Integrable (fun p : Sphere n × Sphere n => b (sphereDot p.1 p.2)) (μ.prod μ) :=
        Integrable.of_bound (hb_meas.comp continuous_sphereDot.measurable).aestronglyMeasurable C
          (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hb0 _)]; exact hbC _)
      have hint_w3 : Integrable w3 μ3 :=
        Integrable.of_bound hw3_meas.aestronglyMeasurable (C ^ 3)
          (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hw3_bd p).1]; exact (hw3_bd p).2)
      have hint_b1 : ∫ x, ∫ y, b (sphereDot x y) ∂μ ∂μ = 1 := by
        rw [← integral_prod _ hint_b,
          ← integral_map continuous_sphereDot.measurable.aemeasurable hb_meas.aestronglyMeasurable,
          hlaw, hb_int1]
      have h_int_nn : 0 ≤ ∫ x, anchoredFunctional μ L b ![x] (fun p => f p.1 * f p.2) ∂μ :=
        integral_nonneg hanch_x
      simp_rw [heval_x] at h_int_nn
      have hI1 : Integrable (fun x : Sphere n => ∫ y, b (sphereDot x y) ∂μ) μ := hint_b.integral_prod_left
      have hI3 : Integrable (fun x : Sphere n =>
          ∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) ∂μ ∂μ) μ := by
        have h1 := hint_w3.integral_prod_left
        refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
        have hint2 : Integrable (fun q : Sphere n × Sphere n =>
            b (sphereDot x q.1) * b (sphereDot x q.2) * b (sphereDot q.1 q.2)) (μ.prod μ) :=
          Integrable.of_bound
            (((hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_fst)).measurable).mul
              (hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_snd)).measurable)).mul
              (hb_meas.comp continuous_sphereDot.measurable)).aestronglyMeasurable
            (C ^ 3) (Filter.Eventually.of_forall fun q => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hw3_bd (x, q)).1]; exact (hw3_bd (x, q)).2)
        exact integral_prod _ hint2
      rw [integral_add (int_add (int_add (integrable_const _) (hI1.const_mul _)) (hI1.const_mul _)) (hI3.const_mul _),
        integral_add (int_add (integrable_const _) (hI1.const_mul _)) (hI1.const_mul _),
        integral_add (integrable_const _) (hI1.const_mul _),
        integral_const, smul_eq_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        hint_b1] at h_int_nn
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, mul_one] at h_int_nn
      rw [hZ_eq]; linarith
    -- Step 3: Verify the Gegenbauer pair constraints on σ0.
    have hpair_cont : ∀ j : Fin d, 0 ≤ 3 + ∫ u : Set.Icc (-1 : ℝ) s, P (j.1 + 1) u.1 ∂σ0 := by
      intro j
      rw [hσ0_int_ext (P (j.1 + 1)) (hP_cont (j.1 + 1))]
      have horth := h_pair_orth (j.1 + 1) (Nat.succ_pos j.1)
      have hge : -ρ ≤ ∫ t, b t * P (j.1 + 1) t ∂ν := (abs_le.mp horth).1
      nlinarith
    -- Step 4: Verify the symmetrized 3-point PSD matrix constraints on (σ0, σD) for every k ≤ d.
    have hmat_cont : ∀ (k : Fin (d + 1)) (v : Fin (d - k.1 + 1) → ℝ),
        0 ≤ quadForm (S k (1, 1, 1)) v +
          (∫ u : Set.Icc (-1 : ℝ) s, quadForm (S k (u.1, u.1, 1)) v ∂σ0) +
          (∫ p : BVD s, quadForm (S k p.1) v ∂σD) := by
      intro k v
      -- Helper: quadForm (S k p) v is continuous and equals average of quadForm (Y k (perm p)) v.
      have hqY_cont : Continuous (fun p : ℝ × ℝ × ℝ => quadForm (Y k p) v) := by
        unfold quadForm
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp (hY_cont k)))
      have hqS_cont : Continuous (fun p : ℝ × ℝ × ℝ => quadForm (S k p) v) := by
        unfold quadForm
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp (hS_cont k)))
      have hqS_avg : ∀ u v' t : ℝ, quadForm (S k (u, v', t)) v =
          (1 / 6 : ℝ) * (quadForm (Y k (u, v', t)) v + quadForm (Y k (u, t, v')) v +
            quadForm (Y k (v', u, t)) v + quadForm (Y k (v', t, u)) v +
            quadForm (Y k (t, u, v')) v + quadForm (Y k (t, v', u)) v) := fun u v' t => by
        rw [hS_sym k u v' t]
        unfold quadForm
        have h16 : ∀ a c : ℝ, a * ((1 / 6 : ℝ) * c) = (1 / 6 : ℝ) * (a * c) := fun _ _ => by ring
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h16, mul_add,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      -- For each pole x, sum anchored_rank_one_nonneg over Gram coordinates α : Fin r.
      have h_pole_nn : ∀ x : Sphere n,
          0 ≤ quadForm (Y k (1, 1, 1)) v +
            L * (∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, 1, sphereDot x y)) v ∂μ) +
            L * (∫ y, b (sphereDot x y) * quadForm (Y k (1, sphereDot x y, sphereDot x y)) v ∂μ) +
            L * (∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, sphereDot x y, 1)) v ∂μ) +
            L ^ 2 * (∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
              quadForm (Y k (sphereDot x y, sphereDot x z, sphereDot y z)) v ∂μ ∂μ) := by
        intro x
        obtain ⟨r, E, hE_cont, hE_eq⟩ := hY_gram x k
        let h : Fin r → Sphere n → ℝ := fun α y => ∑ i : Fin (d - k.1 + 1), v i * E y i α
        have hh_cont : ∀ α, Continuous (h α) := fun α =>
          continuous_finsetSum _ fun i _ =>
            continuous_const.mul ((continuous_apply α).comp ((continuous_apply i).comp hE_cont))
        have hY_sum : ∀ y z : Sphere n,
            quadForm (Y k (sphereDot x y, sphereDot x z, sphereDot y z)) v =
              ∑ α : Fin r, h α y * h α z := fun y z => by
          rw [hE_eq y z]
          unfold quadForm
          simp only [Matrix.mul_apply, Matrix.transpose_apply, h, Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_rhs => arg 2; ext α; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have h_each_α : ∀ α : Fin r,
            0 ≤ (h α x) ^ 2 +
              L * (∫ y, b (sphereDot x y) * (h α y * h α x) ∂μ) +
              L * (∫ y, b (sphereDot x y) * (h α x * h α y) ∂μ) +
              L * (∫ y, b (sphereDot x y) * (h α y * h α y) ∂μ) +
              L ^ 2 * (∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
                (h α y * h α z) ∂μ ∂μ) := by
          intro α
          let fα : Slot n → ℝ := Sum.elim (fun _ => 0) (h α)
          obtain ⟨Bα, hBα⟩ := isCompact_univ.exists_bound_of_continuousOn (hh_cont α).continuousOn
          have hann := anchored_rank_one_nonneg μ hlaw hL hρ hC (by simpa using hsmall1)
            hb_meas hb_bounds hb_bd hspec ![x] fα (hh_cont α).measurable
            ⟨Bα, fun y => by simpa [fα, Real.norm_eq_abs] using hBα y (Set.mem_univ y)⟩
          have heq_α : anchoredFunctional μ L b ![x] (fun p => fα p.1 * fα p.2) =
              (h α x) ^ 2 +
              L * (∫ y, b (sphereDot x y) * (h α y * h α x) ∂μ) +
              L * (∫ y, b (sphereDot x y) * (h α x * h α y) ∂μ) +
              L * (∫ y, b (sphereDot x y) * (h α y * h α y) ∂μ) +
              L ^ 2 * (∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
                (h α y * h α z) ∂μ ∂μ) := by
            unfold anchoredFunctional
            simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
              Finset.prod_singleton, Fin.default_eq_zero, Matrix.cons_val_zero, Sum.map_inl,
              Sum.map_inr, fα, Sum.elim_inl, Sum.elim_inr, zero_mul, mul_zero, zero_add, sq]
          linarith
        have hsum_nn := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin r))) fun α _ => h_each_α α
        -- Helper integrability for pulling Finset.sum inside integrals.
        have hint_1 : ∀ (g : Sphere n → ℝ), Continuous g →
            Integrable (fun y => b (sphereDot x y) * g y) μ := fun g hg => by
          obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
          refine Integrable.of_bound
            ((hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable).mul
              hg.measurable).aestronglyMeasurable
            (C * max Bg 0) (Filter.Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb0 _)]
          exact mul_le_mul (hbC _) (le_trans (by simpa [Real.norm_eq_abs] using hBg y (Set.mem_univ y)) (le_max_left _ _))
            (abs_nonneg _) hC
        have hint_2 : ∀ (g : Sphere n × Sphere n → ℝ), Continuous g →
            Integrable (fun q : Sphere n × Sphere n =>
              b (sphereDot x q.1) * b (sphereDot x q.2) * b (sphereDot q.1 q.2) * g q) (μ.prod μ) := fun g hg => by
          obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
          refine Integrable.of_bound
            ((((hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_fst)).measurable).mul
               (hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_snd)).measurable)).mul
               (hb_meas.comp continuous_sphereDot.measurable)).mul hg.measurable).aestronglyMeasurable
            (C ^ 3 * max Bg 0) (Filter.Eventually.of_forall fun q => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw3_bd (x, q)).1]
          exact mul_le_mul (hw3_bd (x, q)).2 (le_trans (by simpa [Real.norm_eq_abs] using hBg q (Set.mem_univ q)) (le_max_left _ _))
            (abs_nonneg _) (by positivity)
        have ht1 : ∑ α : Fin r, (h α x) ^ 2 = quadForm (Y k (1, 1, 1)) v := by
          have := hY_sum x x; simp only [sphereDot_self] at this
          rw [this]; exact Finset.sum_congr rfl fun α _ => sq (h α x)
        have ht2 : ∑ α : Fin r, ∫ y, b (sphereDot x y) * (h α y * h α x) ∂μ =
            ∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, 1, sphereDot x y)) v ∂μ := by
          rw [← integral_finsetSum Finset.univ fun α _ =>
            hint_1 (fun y => h α y * h α x) ((hh_cont α).mul continuous_const)]
          congr 1; ext y; rw [← Finset.mul_sum]; congr 1
          have := hY_sum y x; rw [sphereDot_self, sphereDot_symm y x] at this; exact this.symm
        have ht3 : ∑ α : Fin r, ∫ y, b (sphereDot x y) * (h α x * h α y) ∂μ =
            ∫ y, b (sphereDot x y) * quadForm (Y k (1, sphereDot x y, sphereDot x y)) v ∂μ := by
          rw [← integral_finsetSum Finset.univ fun α _ =>
            hint_1 (fun y => h α x * h α y) (continuous_const.mul (hh_cont α))]
          congr 1; ext y; rw [← Finset.mul_sum]; congr 1
          have := hY_sum x y; rw [sphereDot_self] at this; exact this.symm
        have ht4 : ∑ α : Fin r, ∫ y, b (sphereDot x y) * (h α y * h α y) ∂μ =
            ∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, sphereDot x y, 1)) v ∂μ := by
          rw [← integral_finsetSum Finset.univ fun α _ =>
            hint_1 (fun y => h α y * h α y) ((hh_cont α).mul (hh_cont α))]
          congr 1; ext y; rw [← Finset.mul_sum]; congr 1
          have := hY_sum y y; rw [sphereDot_self] at this; exact this.symm
        have ht5 : ∑ α : Fin r, (∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
              (h α y * h α z) ∂μ ∂μ) =
            ∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
              quadForm (Y k (sphereDot x y, sphereDot x z, sphereDot y z)) v ∂μ ∂μ := by
          have hrew_α : ∀ α : Fin r, (∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
                (h α y * h α z) ∂μ ∂μ) =
              ∫ q : Sphere n × Sphere n, b (sphereDot x q.1) * b (sphereDot x q.2) * b (sphereDot q.1 q.2) *
                (h α q.1 * h α q.2) ∂(μ.prod μ) := fun α =>
            (integral_prod _ (hint_2 (fun q => h α q.1 * h α q.2)
              (((hh_cont α).comp continuous_fst).mul ((hh_cont α).comp continuous_snd)))).symm
          have hrew_rhs : (∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
                quadForm (Y k (sphereDot x y, sphereDot x z, sphereDot y z)) v ∂μ ∂μ) =
              ∫ q : Sphere n × Sphere n, b (sphereDot x q.1) * b (sphereDot x q.2) * b (sphereDot q.1 q.2) *
                quadForm (Y k (sphereDot x q.1, sphereDot x q.2, sphereDot q.1 q.2)) v ∂(μ.prod μ) :=
            (integral_prod _ (hint_2 (fun q => quadForm (Y k (sphereDot x q.1, sphereDot x q.2, sphereDot q.1 q.2)) v) (hqY_cont.comp
              ((continuous_sphereDot.comp (continuous_const.prodMk continuous_fst)).prodMk
               ((continuous_sphereDot.comp (continuous_const.prodMk continuous_snd)).prodMk
                continuous_sphereDot))))).symm
          simp_rw [hrew_α, hrew_rhs]
          rw [← integral_finsetSum Finset.univ fun α _ =>
            hint_2 (fun q => h α q.1 * h α q.2)
              (((hh_cont α).comp continuous_fst).mul ((hh_cont α).comp continuous_snd))]
          congr 1; ext ⟨y, z⟩; rw [← Finset.mul_sum, hY_sum y z]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_nn
        rw [ht1, ht2, ht3, ht4, ht5] at hsum_nn
        exact hsum_nn
      -- Integrate h_pole_nn over x ∂μ!
      have hint_all : 0 ≤ ∫ x,
          (quadForm (Y k (1, 1, 1)) v +
            L * (∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, 1, sphereDot x y)) v ∂μ) +
            L * (∫ y, b (sphereDot x y) * quadForm (Y k (1, sphereDot x y, sphereDot x y)) v ∂μ) +
            L * (∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, sphereDot x y, 1)) v ∂μ) +
            L ^ 2 * (∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
              quadForm (Y k (sphereDot x y, sphereDot x z, sphereDot y z)) v ∂μ ∂μ)) ∂μ :=
        integral_nonneg h_pole_nn
      -- Integrability of each term in x:
      have hint_pair_g : ∀ (g : ℝ → ℝ), Continuous g →
          Integrable (fun p : Sphere n × Sphere n => b (sphereDot p.1 p.2) * g (sphereDot p.1 p.2)) (μ.prod μ) := by
        intro g hg
        obtain ⟨Bg, hBg⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
        refine Integrable.of_bound
          ((hb_meas.comp continuous_sphereDot.measurable).mul (hg.comp continuous_sphereDot).measurable).aestronglyMeasurable
          (C * max Bg 0) (Filter.Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb0 _)]
        exact mul_le_mul (hbC _) ((show |g (sphereDot p.1 p.2)| ≤ Bg by
          simpa [Real.norm_eq_abs] using hBg _ (sphereDot_mem_Icc p.1 p.2)).trans (le_max_left _ _))
          (abs_nonneg _) hC
      have hint_pair_eval : ∀ (g : ℝ → ℝ), Continuous g →
          ∫ x, ∫ y, b (sphereDot x y) * g (sphereDot x y) ∂μ ∂μ = ∫ t, b t * g t ∂ν := fun g hg => by
        have hmul_m : Measurable (fun t => b t * g t) := hb_meas.mul hg.measurable
        rw [← integral_prod _ (hint_pair_g g hg),
          ← integral_map continuous_sphereDot.measurable.aemeasurable hmul_m.aestronglyMeasurable,
          hlaw]
      have hqY_tr_int : Integrable (fun p : Sphere n × Sphere n × Sphere n =>
          w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v) μ3 := by
        have hc : Continuous (fun p : Sphere n × Sphere n × Sphere n =>
            quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v) :=
          hqY_cont.comp
            ((continuous_sphereDot.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
             ((continuous_sphereDot.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
              (continuous_sphereDot.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))))
        obtain ⟨BY, hBY⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
        refine Integrable.of_bound (hw3_meas.mul hc.measurable).aestronglyMeasurable
          (C ^ 3 * max BY 0) (Filter.Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw3_bd p).1]
        exact mul_le_mul (hw3_bd p).2 ((show |quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v| ≤ BY by
          simpa [Real.norm_eq_abs] using hBY p (Set.mem_univ p)).trans (le_max_left _ _))
          (abs_nonneg _) (by positivity)
      have hI_g1 : Integrable (fun x : Sphere n =>
          ∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, 1, sphereDot x y)) v ∂μ) μ :=
        (hint_pair_g (fun t => quadForm (Y k (t, 1, t)) v)
          (hqY_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_id)))).integral_prod_left
      have hI_g2 : Integrable (fun x : Sphere n =>
          ∫ y, b (sphereDot x y) * quadForm (Y k (1, sphereDot x y, sphereDot x y)) v ∂μ) μ :=
        (hint_pair_g (fun t => quadForm (Y k (1, t, t)) v)
          (hqY_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_id)))).integral_prod_left
      have hI_g3 : Integrable (fun x : Sphere n =>
          ∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, sphereDot x y, 1)) v ∂μ) μ :=
        (hint_pair_g (fun t => quadForm (Y k (t, t, 1)) v)
          (hqY_cont.comp (continuous_id.prodMk (continuous_id.prodMk continuous_const)))).integral_prod_left
      have hI_tr : Integrable (fun x : Sphere n =>
          ∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
            quadForm (Y k (sphereDot x y, sphereDot x z, sphereDot y z)) v ∂μ ∂μ) μ := by
        have h1 := hqY_tr_int.integral_prod_left
        refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
        have hc : Continuous (fun q : Sphere n × Sphere n =>
            quadForm (Y k (sphereDot x q.1, sphereDot x q.2, sphereDot q.1 q.2)) v) :=
          hqY_cont.comp
            ((continuous_sphereDot.comp (continuous_const.prodMk continuous_fst)).prodMk
             ((continuous_sphereDot.comp (continuous_const.prodMk continuous_snd)).prodMk
              continuous_sphereDot))
        obtain ⟨BY, hBY⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
        have hint2 : Integrable (fun q : Sphere n × Sphere n =>
            w3 (x, q) * quadForm (Y k (sphereDot x q.1, sphereDot x q.2, sphereDot q.1 q.2)) v) (μ.prod μ) := by
          refine Integrable.of_bound
            ((((hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_fst)).measurable).mul
               (hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_snd)).measurable)).mul
               (hb_meas.comp continuous_sphereDot.measurable)).mul hc.measurable).aestronglyMeasurable
            (C ^ 3 * max BY 0) (Filter.Eventually.of_forall fun q => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw3_bd (x, q)).1]
          exact mul_le_mul (hw3_bd (x, q)).2 ((show |quadForm (Y k (sphereDot x q.1, sphereDot x q.2, sphereDot q.1 q.2)) v| ≤ BY by
            simpa [Real.norm_eq_abs] using hBY q (Set.mem_univ q)).trans (le_max_left _ _))
            (abs_nonneg _) (by positivity)
        exact integral_prod _ hint2
      rw [integral_add (int_add (int_add (int_add (integrable_const _) (hI_g1.const_mul _)) (hI_g2.const_mul _)) (hI_g3.const_mul _)) (hI_tr.const_mul _),
        integral_add (int_add (int_add (integrable_const _) (hI_g1.const_mul _)) (hI_g2.const_mul _)) (hI_g3.const_mul _),
        integral_add (int_add (integrable_const _) (hI_g1.const_mul _)) (hI_g2.const_mul _),
        integral_add (integrable_const _) (hI_g1.const_mul _),
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        hint_pair_eval (fun t => quadForm (Y k (t, 1, t)) v)
          (hqY_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_id))),
        hint_pair_eval (fun t => quadForm (Y k (1, t, t)) v)
          (hqY_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_id))),
        hint_pair_eval (fun t => quadForm (Y k (t, t, 1)) v)
          (hqY_cont.comp (continuous_id.prodMk (continuous_id.prodMk continuous_const)))] at hint_all
      -- Identify each of the 3 parts with S k!
      -- Part A: diagonal (1, 1, 1):
      have hdiag : quadForm (Y k (1, 1, 1)) v = quadForm (S k (1, 1, 1)) v := by
        rw [hqS_avg 1 1 1]; ring
      -- Part B: two-equal terms sum to ∫ quadForm (S k (u, u, 1)) v ∂σ0:
      have htwo : L * (∫ t, b t * quadForm (Y k (t, 1, t)) v ∂ν) +
          L * (∫ t, b t * quadForm (Y k (1, t, t)) v ∂ν) +
          L * (∫ t, b t * quadForm (Y k (t, t, 1)) v ∂ν) =
          ∫ u : Set.Icc (-1 : ℝ) s, quadForm (S k (u.1, u.1, 1)) v ∂σ0 := by
        rw [hσ0_int_ext (fun t => quadForm (S k (t, t, 1)) v)
          (hqS_cont.comp (continuous_id.prodMk (continuous_id.prodMk continuous_const)))]
        have hint_ν : ∀ (g : ℝ → ℝ), Continuous g → Integrable (fun t => b t * g t) ν := fun g hg => by
          obtain ⟨Bg, hBg⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
          refine Integrable.of_bound (hb_meas.mul hg.measurable).aestronglyMeasurable (C * max Bg 0) ?_
          filter_upwards [ae_iff.mpr hν_supp] with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb0 _)]
          exact mul_le_mul (hbC _) (le_trans (by simpa [Real.norm_eq_abs] using hBg t ht) (le_max_left _ _))
            (abs_nonneg _) hC
        have h1 := hint_ν (fun t => quadForm (Y k (t, 1, t)) v)
          (hqY_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_id)))
        have h2 := hint_ν (fun t => quadForm (Y k (1, t, t)) v)
          (hqY_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_id)))
        have h3 := hint_ν (fun t => quadForm (Y k (t, t, 1)) v)
          (hqY_cont.comp (continuous_id.prodMk (continuous_id.prodMk continuous_const)))
        have h12 : Integrable (fun t => b t * quadForm (Y k (t, 1, t)) v + b t * quadForm (Y k (1, t, t)) v) ν :=
          h1.add h2
        rw [← mul_add, ← mul_add, ← integral_add h1 h2, ← integral_add h12 h3]
        have heq_t : ∀ t, b t * quadForm (S k (t, t, 1)) v =
            (1 / 3 : ℝ) * (b t * quadForm (Y k (t, 1, t)) v + b t * quadForm (Y k (1, t, t)) v +
              b t * quadForm (Y k (t, t, 1)) v) := fun t => by
          rw [hqS_avg t t 1]; ring
        simp_rw [heq_t, integral_const_mul]; ring
      -- Part C: distinct-triple term equals ∫ quadForm (S k p) v ∂σD by S_3 symmetry of μ3 and w3!
      have hthree : L ^ 2 * (∫ x, ∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
            quadForm (Y k (sphereDot x y, sphereDot x z, sphereDot y z)) v ∂μ ∂μ ∂μ) =
          ∫ p : BVD s, quadForm (S k p.1) v ∂σD := by
        rw [hσD_int_ext (fun p => quadForm (S k p) v) hqS_cont]
        have h_lhs_prod : (∫ x, ∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
              quadForm (Y k (sphereDot x y, sphereDot x z, sphereDot y z)) v ∂μ ∂μ ∂μ) =
            ∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v ∂μ3 := by
          rw [integral_prod _ hqY_tr_int]
          congr 1; ext x
          have hc : Continuous (fun q : Sphere n × Sphere n =>
              quadForm (Y k (sphereDot x q.1, sphereDot x q.2, sphereDot q.1 q.2)) v) :=
            hqY_cont.comp
              ((continuous_sphereDot.comp (continuous_const.prodMk continuous_fst)).prodMk
               ((continuous_sphereDot.comp (continuous_const.prodMk continuous_snd)).prodMk
                continuous_sphereDot))
          obtain ⟨BY, hBY⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
          have hint2 : Integrable (fun q : Sphere n × Sphere n =>
              w3 (x, q) * quadForm (Y k (sphereDot x q.1, sphereDot x q.2, sphereDot q.1 q.2)) v) (μ.prod μ) :=
            Integrable.of_bound
              ((((hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_fst)).measurable).mul
                 (hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_snd)).measurable)).mul
                 (hb_meas.comp continuous_sphereDot.measurable)).mul hc.measurable).aestronglyMeasurable
              (C ^ 3 * max BY 0) (Filter.Eventually.of_forall fun q => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw3_bd (x, q)).1]
                exact mul_le_mul (hw3_bd (x, q)).2
                  (le_trans (by simpa [Real.norm_eq_abs] using hBY q (Set.mem_univ q)) (le_max_left _ _))
                  (abs_nonneg _) (by positivity))
          exact (integral_prod _ hint2).symm
        rw [h_lhs_prod]; congr 1
        -- Use MeasurePreserving of S_3 permutations on (Fin 3 → Sphere n) to average over all 6 permutations.
        let e3 : (Fin 3 → Sphere n) ≃ᵐ (Sphere n × Sphere n × Sphere n) :=
          { toFun := fun x => (x 0, x 1, x 2)
            invFun := fun p => ![p.1, p.2.1, p.2.2]
            left_inv := fun x => by ext i; fin_cases i <;> rfl
            right_inv := fun ⟨_, _, _⟩ => rfl
            measurable_toFun := (measurable_pi_apply 0).prodMk
              ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
            measurable_invFun := measurable_pi_iff.mpr fun i => by
              fin_cases i
              · exact measurable_fst
              · exact measurable_fst.comp measurable_snd
              · exact measurable_snd.comp measurable_snd }
        have hmp3 : MeasurePreserving e3 (Measure.pi fun _ : Fin 3 => μ) μ3 := by
          have h1 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) (0 : Fin 3)
          have h2 := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
          have hcomp := ((MeasurePreserving.id μ).prod h2).comp h1
          have heq_fn : (Prod.map id ⇑(MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Sphere n)) ∘
              ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Sphere n) 0)) = ⇑e3 := by
            funext x; rfl
          rwa [heq_fn] at hcomp
        have hperm_eq : ∀ (σ : Equiv.Perm (Fin 3)),
            (∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v ∂μ3) =
            ∫ p, w3 p * quadForm (Y k (sphereDot (e3.symm p (σ 0)) (e3.symm p (σ 1)),
              sphereDot (e3.symm p (σ 0)) (e3.symm p (σ 2)),
              sphereDot (e3.symm p (σ 1)) (e3.symm p (σ 2)))) v ∂μ3 := by
          intro σ
          have hA : ∀ (G : Sphere n × Sphere n × Sphere n → ℝ),
              ∫ p, G p ∂μ3 = ∫ x, G (e3 x) ∂(Measure.pi fun _ : Fin 3 => μ) := fun G =>
            (hmp3.integral_comp e3.measurableEmbedding G).symm
          rw [hA, hA, ← integral_pi_perm μ σ]
          congr 1; ext x
          have hw_inv : w3 (e3 (x ∘ σ)) = w3 (e3 x) := by
            have hpp : ∀ y : Fin 3 → Sphere n, w3 (e3 y) = pairProd b y := fun y => by
              unfold pairProd w3
              rw [Fin.prod_univ_three]
              have h0 : Finset.univ.filter (fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
              have h1 : Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
              have h2 : Finset.univ.filter (fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
              rw [h0, h1, h2, Finset.prod_pair (by decide), Finset.prod_singleton,
                Finset.prod_empty, mul_one]; rfl
            rw [hpp, hpp, pairProd_comp_equiv]
          rw [hw_inv, e3.symm_apply_apply]
          rfl
        -- Instantiate the 6 permutations of Fin 3 giving all 6 permutations of (u, v, t)!
        let σ1 : Equiv.Perm (Fin 3) := Equiv.refl _
        let σ2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        let σ3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        let σ4 : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
        let σ5 : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
        let σ6 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        have hI : ∀ (G : ℝ × ℝ × ℝ → ℝ), Continuous G →
            Integrable (fun p : Sphere n × Sphere n × Sphere n =>
              w3 p * G (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) μ3 :=
          fun G hGc => by
          have hc : Continuous (fun p : Sphere n × Sphere n × Sphere n =>
              G (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) :=
            hGc.comp
              ((continuous_sphereDot.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
               ((continuous_sphereDot.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
                (continuous_sphereDot.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))))
          obtain ⟨BG, hBG⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
          exact Integrable.of_bound (hw3_meas.mul hc.measurable).aestronglyMeasurable
            (C ^ 3 * max BG 0) (Filter.Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw3_bd p).1]
              exact mul_le_mul (hw3_bd p).2
                (le_trans (by simpa [Real.norm_eq_abs] using hBG p (Set.mem_univ p)) (le_max_left _ _))
                (abs_nonneg _) (by positivity))
        have hp1 : (∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v ∂μ3) =
            ∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v ∂μ3 := rfl
        have hp2 : (∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v ∂μ3) =
            ∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.2, sphereDot p.1 p.2.1, sphereDot p.2.1 p.2.2)) v ∂μ3 := by
          rw [hperm_eq σ2]; congr 1; ext ⟨x, y, z⟩
          rw [show σ2 0 = 0 by decide, show σ2 1 = 2 by decide, show σ2 2 = 1 by decide]
          simp [e3, sphereDot_symm z y]
        have hp3 : (∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v ∂μ3) =
            ∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.2.1 p.2.2, sphereDot p.1 p.2.2)) v ∂μ3 := by
          rw [hperm_eq σ3]; congr 1; ext ⟨x, y, z⟩
          rw [show σ3 0 = 1 by decide, show σ3 1 = 0 by decide, show σ3 2 = 2 by decide]
          simp [e3, sphereDot_symm y x]
        have hp4 : (∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v ∂μ3) =
            ∫ p, w3 p * quadForm (Y k (sphereDot p.2.1 p.2.2, sphereDot p.1 p.2.1, sphereDot p.1 p.2.2)) v ∂μ3 := by
          rw [hperm_eq σ5]; congr 1; ext ⟨x, y, z⟩
          rw [show σ5 0 = 1 by decide, show σ5 1 = 2 by decide, show σ5 2 = 0 by decide]
          simp [e3, sphereDot_symm y x, sphereDot_symm z x]
        have hp5 : (∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v ∂μ3) =
            ∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2, sphereDot p.1 p.2.1)) v ∂μ3 := by
          rw [hperm_eq σ4]; congr 1; ext ⟨x, y, z⟩
          rw [show σ4 0 = 2 by decide, show σ4 1 = 0 by decide, show σ4 2 = 1 by decide]
          simp [e3, sphereDot_symm z x, sphereDot_symm z y]
        have hp6 : (∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v ∂μ3) =
            ∫ p, w3 p * quadForm (Y k (sphereDot p.2.1 p.2.2, sphereDot p.1 p.2.2, sphereDot p.1 p.2.1)) v ∂μ3 := by
          rw [hperm_eq σ6]; congr 1; ext ⟨x, y, z⟩
          rw [show σ6 0 = 2 by decide, show σ6 1 = 1 by decide, show σ6 2 = 0 by decide]
          simp [e3, sphereDot_symm z y, sphereDot_symm z x, sphereDot_symm y x]
        have hI1 := hI (fun q => quadForm (Y k (q.1, q.2.1, q.2.2)) v) hqY_cont
        have hI2 := hI (fun q => quadForm (Y k (q.1, q.2.2, q.2.1)) v)
          (hqY_cont.comp (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))))
        have hI3 := hI (fun q => quadForm (Y k (q.2.1, q.1, q.2.2)) v)
          (hqY_cont.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
        have hI4 := hI (fun q => quadForm (Y k (q.2.1, q.2.2, q.1)) v)
          (hqY_cont.comp ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))
        have hI5 := hI (fun q => quadForm (Y k (q.2.2, q.1, q.2.1)) v)
          (hqY_cont.comp ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
        have hI6 := hI (fun q => quadForm (Y k (q.2.2, q.2.1, q.1)) v)
          (hqY_cont.comp ((continuous_snd.comp continuous_snd).prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_fst)))
        have int_add3 : ∀ {f g : Sphere n × Sphere n × Sphere n → ℝ},
            Integrable f μ3 → Integrable g μ3 → Integrable (fun p => f p + g p) μ3 :=
          fun hf hg => hf.add hg
        have havg_eq : (∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v ∂μ3) =
            (1 / 6 : ℝ) * ((∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2)) v ∂μ3) +
              (∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.1, sphereDot p.2.1 p.2.2, sphereDot p.1 p.2.2)) v ∂μ3) +
              (∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.2, sphereDot p.1 p.2.1, sphereDot p.2.1 p.2.2)) v ∂μ3) +
              (∫ p, w3 p * quadForm (Y k (sphereDot p.1 p.2.2, sphereDot p.2.1 p.2.2, sphereDot p.1 p.2.1)) v ∂μ3) +
              (∫ p, w3 p * quadForm (Y k (sphereDot p.2.1 p.2.2, sphereDot p.1 p.2.1, sphereDot p.1 p.2.2)) v ∂μ3) +
              (∫ p, w3 p * quadForm (Y k (sphereDot p.2.1 p.2.2, sphereDot p.1 p.2.2, sphereDot p.1 p.2.1)) v ∂μ3)) := by
          rw [← hp3, ← hp2, ← hp5, ← hp4, ← hp6]; ring
        rw [havg_eq, ← integral_add hI1 hI2, ← integral_add (int_add3 hI1 hI2) hI3,
          ← integral_add (int_add3 (int_add3 hI1 hI2) hI3) hI4,
          ← integral_add (int_add3 (int_add3 (int_add3 hI1 hI2) hI3) hI4) hI5,
          ← integral_add (int_add3 (int_add3 (int_add3 (int_add3 hI1 hI2) hI3) hI4) hI5) hI6,
          ← integral_const_mul]
        congr 1; ext ⟨x, y, z⟩
        have hperm := hS_perm k (sphereDot x y) (sphereDot x z) (sphereDot y z)
        dsimp only [map3]; rw [hperm, hqS_avg]; ring
      rw [hdiag] at hint_all
      linarith
    -- Step 5: Apply Carathéodory compression on Set.Icc (-1) s and on BVD s separately!
    let idxMat := Σ k : Fin (d + 1), Fin (d - k.1 + 1) × Fin (d - k.1 + 1)
    let e0 : (Fin d ⊕ idxMat) ≃ Fin (Fintype.card (Fin d ⊕ idxMat)) := Fintype.equivFin _
    let eD : idxMat ≃ Fin (Fintype.card idxMat) := Fintype.equivFin _
    let Φ0 : Set.Icc (-1 : ℝ) s → (Fin (Fintype.card (Fin d ⊕ idxMat)) → ℝ) := fun u i =>
      match e0.symm i with
      | Sum.inl j => P (j.1 + 1) u.1
      | Sum.inr ⟨k, r, c⟩ => S k (u.1, u.1, 1) r c
    have hΦ0_cont : Continuous Φ0 := by
      refine continuous_pi fun i => ?_
      dsimp only [Φ0]
      cases h : e0.symm i with
      | inl j => exact (hP_cont (j.1 + 1)).comp continuous_subtype_val
      | inr q =>
        rcases q with ⟨k, r, c⟩
        exact ((continuous_apply c).comp ((continuous_apply r).comp
          ((hS_cont k).comp (continuous_subtype_val.prodMk (continuous_subtype_val.prodMk continuous_const)))))
    let ΦD : BVD s → (Fin (Fintype.card idxMat) → ℝ) := fun p i =>
      let ⟨k, r, c⟩ := eD.symm i
      S k p.1 r c
    have hΦD_cont : Continuous ΦD := by
      refine continuous_pi fun i => ?_
      dsimp only [ΦD]
      rcases h : eD.symm i with ⟨k, r, c⟩
      exact (continuous_apply c).comp ((continuous_apply r).comp ((hS_cont k).comp continuous_subtype_val))
    have : CompactSpace (Set.Icc (-1 : ℝ) s) := isCompact_iff_compactSpace.mp isCompact_Icc
    have : CompactSpace (BVD s) := isCompact_iff_compactSpace.mp (isCompact_BVD s)
    obtain ⟨x0, hx0_nn, hx0_mass, hx0_int⟩ := caratheodory_measure_compression σ0 Φ0 hΦ0_cont
    obtain ⟨xD, hxD_nn, hxD_mass, hxD_int⟩ := caratheodory_measure_compression σD ΦD hΦD_cont
    refine ⟨x0, xD, ⟨hx0_nn, hxD_nn, ?_, ?_, ?_⟩, ?_⟩
    · intro a b'
      rw [hx0_mass, hxD_mass, hσ0_mass]
      have hcalc : (1 / 3 : ℝ) * (3 * L) = L := by ring
      rw [hcalc]
      exact h2x2_cont a b'
    · intro j
      have hj := hx0_int (e0 (Sum.inl j))
      simp only [Φ0, Equiv.symm_apply_apply] at hj
      rw [hj]; exact hpair_cont j
    · intro k v
      have hx0_q : (x0.sum fun u c => c * quadForm (S k (u.1, u.1, 1)) v) =
          ∫ u : Set.Icc (-1 : ℝ) s, quadForm (S k (u.1, u.1, 1)) v ∂σ0 := by
        unfold quadForm
        have h1 : (x0.sum fun u c => c * ∑ r, ∑ col, v r * v col * S k (u.1, u.1, 1) r col) =
            ∑ r, ∑ col, v r * v col * (x0.sum fun u c => c * S k (u.1, u.1, 1) r col) := by
          unfold Finsupp.sum
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun col _ =>
            Finset.sum_congr rfl fun u _ => by ring
        have hint_entry : ∀ r col, Integrable (fun u : Set.Icc (-1 : ℝ) s =>
            v r * v col * S k (u.1, u.1, 1) r col) σ0 := fun r col => by
          have hc : Continuous (fun u : Set.Icc (-1 : ℝ) s => v r * v col * S k (u.1, u.1, 1) r col) :=
            continuous_const.mul ((continuous_apply col).comp ((continuous_apply r).comp
              ((hS_cont k).comp (continuous_subtype_val.prodMk (continuous_subtype_val.prodMk continuous_const)))))
          obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
          exact Integrable.of_bound hc.aestronglyMeasurable B (Filter.Eventually.of_forall fun u => hB u (Set.mem_univ u))
        rw [h1, integral_finsetSum Finset.univ fun r _ => integrable_finsetSum Finset.univ fun col _ => hint_entry r col]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [integral_finsetSum Finset.univ fun col _ => hint_entry r col]
        refine Finset.sum_congr rfl fun col _ => ?_
        rw [integral_const_mul]
        congr 1
        have hrc := hx0_int (e0 (Sum.inr ⟨k, r, col⟩))
        simpa [Φ0] using hrc
      have hxD_q : (xD.sum fun p c => c * quadForm (S k p.1) v) =
          ∫ p : BVD s, quadForm (S k p.1) v ∂σD := by
        unfold quadForm
        have h1 : (xD.sum fun p c => c * ∑ r, ∑ col, v r * v col * S k p.1 r col) =
            ∑ r, ∑ col, v r * v col * (xD.sum fun p c => c * S k p.1 r col) := by
          unfold Finsupp.sum
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun col _ =>
            Finset.sum_congr rfl fun p _ => by ring
        have hint_entry : ∀ r col, Integrable (fun p : BVD s =>
            v r * v col * S k p.1 r col) σD := fun r col => by
          have hc : Continuous (fun p : BVD s => v r * v col * S k p.1 r col) :=
            continuous_const.mul ((continuous_apply col).comp ((continuous_apply r).comp
              ((hS_cont k).comp continuous_subtype_val)))
          obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
          exact Integrable.of_bound hc.aestronglyMeasurable B (Filter.Eventually.of_forall fun p => hB p (Set.mem_univ p))
        rw [h1, integral_finsetSum Finset.univ fun r _ => integrable_finsetSum Finset.univ fun col _ => hint_entry r col]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [integral_finsetSum Finset.univ fun col _ => hint_entry r col]
        refine Finset.sum_congr rfl fun col _ => ?_
        rw [integral_const_mul]
        congr 1
        have hrc := hxD_int (eD ⟨k, r, col⟩)
        simpa [ΦD] using hrc
      rw [hx0_q, hxD_q]
      exact hmat_cont k v
    · rw [hx0_mass, hσ0_mass]; ring
  · -- Degenerate case: BVD s is empty, so w3 = 0 everywhere and xD = 0 suffices!
    have hw3_zero : ∀ p : Sphere n × Sphere n × Sphere n, w3 p = 0 := by
      intro p; by_contra hne
      have h1 : sphereDot p.1 p.2.1 ≤ s := by
        by_contra hgt; exact hne (by simp [w3, hb_gt _ (lt_of_not_ge hgt)])
      have h2 : sphereDot p.1 p.2.2 ≤ s := by
        by_contra hgt; exact hne (by simp [w3, hb_gt _ (lt_of_not_ge hgt)])
      have h3 : sphereDot p.2.1 p.2.2 ≤ s := by
        by_contra hgt; exact hne (by simp [w3, hb_gt _ (lt_of_not_ge hgt)])
      exact hBVD_ne ⟨_, sort3_sphereDot_mem_BVD h1 h2 h3⟩
    -- Exact same argument as above with Z = 0 and xD = 0!
    have h2x2_cont : ∀ a b' : ℝ, 0 ≤ a ^ 2 + 2 * a * b' * L + b' ^ 2 * L := by
      intro a b'
      let f : Slot n → ℝ := Sum.elim (fun _ => a - b') (fun _ => b')
      have hanch_x : ∀ x : Sphere n, 0 ≤ anchoredFunctional μ L b ![x] (fun p => f p.1 * f p.2) := fun x =>
        anchored_rank_one_nonneg μ hlaw hL hρ hC (by simpa using hsmall1)
          hb_meas hb_bounds hb_bd hspec ![x] f measurable_const ⟨|b'|, fun _ => le_refl _⟩
      have heval_x : ∀ x : Sphere n,
          anchoredFunctional μ L b ![x] (fun p => f p.1 * f p.2) =
            a ^ 2 + 2 * a * b' * L * (∫ y, b (sphereDot x y) ∂μ) +
            L * b' ^ 2 * (∫ y, b (sphereDot x y) ∂μ) := by
        intro x; unfold anchoredFunctional
        simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
        have ha_sum : ∑ u : IdxSlot 1, f (Sum.map id ![x] u) = a := by
          rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_one]
          simp [f]
        have hs1 : (∑ u : IdxSlot 1, ∑ v : IdxSlot 1, f (Sum.map id ![x] u) * f (Sum.map id ![x] v)) = a ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ha_sum, sq]
        have hs2 : ∫ y, b (sphereDot x y) * (∑ v : IdxSlot 1, f (Sum.inr y) * f (Sum.map id ![x] v)) ∂μ =
            a * b' * ∫ y, b (sphereDot x y) ∂μ := by
          have : (fun y => b (sphereDot x y) * (∑ v : IdxSlot 1, f (Sum.inr y) * f (Sum.map id ![x] v))) =
              fun y => (a * b') * b (sphereDot x y) := by
            ext y; simp_rw [← Finset.mul_sum, ha_sum]; simp [f]; ring
          rw [this, integral_const_mul]
        have hs3 : ∫ y, b (sphereDot x y) * (∑ u : IdxSlot 1, f (Sum.map id ![x] u) * f (Sum.inr y)) ∂μ =
            a * b' * ∫ y, b (sphereDot x y) ∂μ := by
          have : (fun y => b (sphereDot x y) * (∑ u : IdxSlot 1, f (Sum.map id ![x] u) * f (Sum.inr y))) =
              fun y => (a * b') * b (sphereDot x y) := by
            ext y; simp_rw [← Finset.sum_mul, ha_sum]; simp [f]; ring
          rw [this, integral_const_mul]
        have hs4 : ∫ y, b (sphereDot x y) * (f (Sum.inr y) * f (Sum.inr y)) ∂μ =
            b' ^ 2 * ∫ y, b (sphereDot x y) ∂μ := by
          have : (fun y => b (sphereDot x y) * (f (Sum.inr y) * f (Sum.inr y))) =
              fun y => b' ^ 2 * b (sphereDot x y) := by ext y; simp [f, sq]; ring
          rw [this, integral_const_mul]
        have hs5 : (∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
              (f (Sum.inr y) * f (Sum.inr z)) ∂μ ∂μ) = 0 := by
          have : ∀ y z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
              (f (Sum.inr y) * f (Sum.inr z)) = 0 := fun y z => by
            have := hw3_zero (x, y, z); dsimp only [w3] at this; rw [this, zero_mul]
          simp_rw [this, integral_zero]
        rw [hs1, hs2, hs3, hs4, hs5]; ring
      have hint_b : Integrable (fun p : Sphere n × Sphere n => b (sphereDot p.1 p.2)) (μ.prod μ) :=
        Integrable.of_bound (hb_meas.comp continuous_sphereDot.measurable).aestronglyMeasurable C
          (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hb0 _)]; exact hbC _)
      have hint_b1 : ∫ x, ∫ y, b (sphereDot x y) ∂μ ∂μ = 1 := by
        rw [← integral_prod _ hint_b,
          ← integral_map continuous_sphereDot.measurable.aemeasurable hb_meas.aestronglyMeasurable,
          hlaw, hb_int1]
      have h_int_nn : 0 ≤ ∫ x, anchoredFunctional μ L b ![x] (fun p => f p.1 * f p.2) ∂μ :=
        integral_nonneg hanch_x
      simp_rw [heval_x] at h_int_nn
      have hI1 : Integrable (fun x : Sphere n => ∫ y, b (sphereDot x y) ∂μ) μ := hint_b.integral_prod_left
      rw [integral_add (int_add (integrable_const _) (hI1.const_mul _)) (hI1.const_mul _),
        integral_add (integrable_const _) (hI1.const_mul _),
        integral_const, smul_eq_mul, integral_const_mul, integral_const_mul, hint_b1] at h_int_nn
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, mul_one] at h_int_nn
      linarith
    have hpair_cont : ∀ j : Fin d, 0 ≤ 3 + ∫ u : Set.Icc (-1 : ℝ) s, P (j.1 + 1) u.1 ∂σ0 := by
      intro j; rw [hσ0_int_ext (P (j.1 + 1)) (hP_cont (j.1 + 1))]
      have hge : -ρ ≤ ∫ t, b t * P (j.1 + 1) t ∂ν := (abs_le.mp (h_pair_orth (j.1 + 1) (Nat.succ_pos j.1))).1
      nlinarith
    have hmat_cont : ∀ (k : Fin (d + 1)) (v : Fin (d - k.1 + 1) → ℝ),
        0 ≤ quadForm (S k (1, 1, 1)) v +
          (∫ u : Set.Icc (-1 : ℝ) s, quadForm (S k (u.1, u.1, 1)) v ∂σ0) := by
      intro k v
      have hqY_cont : Continuous (fun p : ℝ × ℝ × ℝ => quadForm (Y k p) v) := by
        unfold quadForm
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp (hY_cont k)))
      have hqS_cont : Continuous (fun p : ℝ × ℝ × ℝ => quadForm (S k p) v) := by
        unfold quadForm
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp (hS_cont k)))
      have hqS_avg : ∀ u v' t : ℝ, quadForm (S k (u, v', t)) v =
          (1 / 6 : ℝ) * (quadForm (Y k (u, v', t)) v + quadForm (Y k (u, t, v')) v +
            quadForm (Y k (v', u, t)) v + quadForm (Y k (v', t, u)) v +
            quadForm (Y k (t, u, v')) v + quadForm (Y k (t, v', u)) v) := fun u v' t => by
        rw [hS_sym k u v' t]; unfold quadForm
        have h16 : ∀ a c : ℝ, a * ((1 / 6 : ℝ) * c) = (1 / 6 : ℝ) * (a * c) := fun _ _ => by ring
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h16, mul_add,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      have h_pole_nn : ∀ x : Sphere n,
          0 ≤ quadForm (Y k (1, 1, 1)) v +
            L * (∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, 1, sphereDot x y)) v ∂μ) +
            L * (∫ y, b (sphereDot x y) * quadForm (Y k (1, sphereDot x y, sphereDot x y)) v ∂μ) +
            L * (∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, sphereDot x y, 1)) v ∂μ) := by
        intro x
        obtain ⟨r, E, hE_cont, hE_eq⟩ := hY_gram x k
        let h : Fin r → Sphere n → ℝ := fun α y => ∑ i : Fin (d - k.1 + 1), v i * E y i α
        have hh_cont : ∀ α, Continuous (h α) := fun α =>
          continuous_finsetSum _ fun i _ =>
            continuous_const.mul ((continuous_apply α).comp ((continuous_apply i).comp hE_cont))
        have hY_sum : ∀ y z : Sphere n,
            quadForm (Y k (sphereDot x y, sphereDot x z, sphereDot y z)) v =
              ∑ α : Fin r, h α y * h α z := fun y z => by
          rw [hE_eq y z]; unfold quadForm
          simp only [Matrix.mul_apply, Matrix.transpose_apply, h, Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_rhs => arg 2; ext α; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
        have h_each_α : ∀ α : Fin r,
            0 ≤ (h α x) ^ 2 +
              L * (∫ y, b (sphereDot x y) * (h α y * h α x) ∂μ) +
              L * (∫ y, b (sphereDot x y) * (h α x * h α y) ∂μ) +
              L * (∫ y, b (sphereDot x y) * (h α y * h α y) ∂μ) := by
          intro α
          let fα : Slot n → ℝ := Sum.elim (fun _ => 0) (h α)
          obtain ⟨Bα, hBα⟩ := isCompact_univ.exists_bound_of_continuousOn (hh_cont α).continuousOn
          have hann := anchored_rank_one_nonneg μ hlaw hL hρ hC (by simpa using hsmall1)
            hb_meas hb_bounds hb_bd hspec ![x] fα (hh_cont α).measurable
            ⟨Bα, fun y => by simpa [fα, Real.norm_eq_abs] using hBα y (Set.mem_univ y)⟩
          have hz5 : (∫ y, ∫ z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) *
              (h α y * h α z) ∂μ ∂μ) = 0 := by
            have : ∀ y z, b (sphereDot x y) * b (sphereDot x z) * b (sphereDot y z) * (h α y * h α z) = 0 :=
              fun y z => by have := hw3_zero (x, y, z); dsimp only [w3] at this; rw [this, zero_mul]
            simp_rw [this, integral_zero]
          unfold anchoredFunctional at hann
          simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
            Finset.prod_singleton, Fin.default_eq_zero, Matrix.cons_val_zero, Sum.map_inl,
            Sum.map_inr, fα, Sum.elim_inl, Sum.elim_inr, zero_mul, mul_zero, zero_add] at hann
          rw [hz5, mul_zero, add_zero, ← sq] at hann; exact hann
        have hsum_nn := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin r))) fun α _ => h_each_α α
        have hint_1 : ∀ (g : Sphere n → ℝ), Continuous g →
            Integrable (fun y => b (sphereDot x y) * g y) μ := fun g hg => by
          obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
          refine Integrable.of_bound
            ((hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable).mul
              hg.measurable).aestronglyMeasurable
            (C * max Bg 0) (Filter.Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb0 _)]
          exact mul_le_mul (hbC _) (le_trans (by simpa [Real.norm_eq_abs] using hBg y (Set.mem_univ y)) (le_max_left _ _))
            (abs_nonneg _) hC
        have ht1 : ∑ α : Fin r, (h α x) ^ 2 = quadForm (Y k (1, 1, 1)) v := by
          have := hY_sum x x; simp only [sphereDot_self] at this
          rw [this]; exact Finset.sum_congr rfl fun α _ => sq (h α x)
        have ht2 : ∑ α : Fin r, ∫ y, b (sphereDot x y) * (h α y * h α x) ∂μ =
            ∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, 1, sphereDot x y)) v ∂μ := by
          rw [← integral_finsetSum Finset.univ fun α _ =>
            hint_1 (fun y => h α y * h α x) ((hh_cont α).mul continuous_const)]
          congr 1; ext y; rw [← Finset.mul_sum]; congr 1
          have := hY_sum y x; rw [sphereDot_self, sphereDot_symm y x] at this; exact this.symm
        have ht3 : ∑ α : Fin r, ∫ y, b (sphereDot x y) * (h α x * h α y) ∂μ =
            ∫ y, b (sphereDot x y) * quadForm (Y k (1, sphereDot x y, sphereDot x y)) v ∂μ := by
          rw [← integral_finsetSum Finset.univ fun α _ =>
            hint_1 (fun y => h α x * h α y) (continuous_const.mul (hh_cont α))]
          congr 1; ext y; rw [← Finset.mul_sum]; congr 1
          have := hY_sum x y; rw [sphereDot_self] at this; exact this.symm
        have ht4 : ∑ α : Fin r, ∫ y, b (sphereDot x y) * (h α y * h α y) ∂μ =
            ∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, sphereDot x y, 1)) v ∂μ := by
          rw [← integral_finsetSum Finset.univ fun α _ =>
            hint_1 (fun y => h α y * h α y) ((hh_cont α).mul (hh_cont α))]
          congr 1; ext y; rw [← Finset.mul_sum]; congr 1
          have := hY_sum y y; rw [sphereDot_self] at this; exact this.symm
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_nn
        rw [ht1, ht2, ht3, ht4] at hsum_nn; exact hsum_nn
      have hint_all : 0 ≤ ∫ x,
          (quadForm (Y k (1, 1, 1)) v +
            L * (∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, 1, sphereDot x y)) v ∂μ) +
            L * (∫ y, b (sphereDot x y) * quadForm (Y k (1, sphereDot x y, sphereDot x y)) v ∂μ) +
            L * (∫ y, b (sphereDot x y) * quadForm (Y k (sphereDot x y, sphereDot x y, 1)) v ∂μ)) ∂μ :=
        integral_nonneg h_pole_nn
      have hint_pair_g : ∀ (g : ℝ → ℝ), Continuous g →
          Integrable (fun p : Sphere n × Sphere n => b (sphereDot p.1 p.2) * g (sphereDot p.1 p.2)) (μ.prod μ) := by
        intro g hg
        obtain ⟨Bg, hBg⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
        refine Integrable.of_bound
          ((hb_meas.comp continuous_sphereDot.measurable).mul (hg.comp continuous_sphereDot).measurable).aestronglyMeasurable
          (C * max Bg 0) (Filter.Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb0 _)]
        exact mul_le_mul (hbC _) ((show |g (sphereDot p.1 p.2)| ≤ Bg by
          simpa [Real.norm_eq_abs] using hBg _ (sphereDot_mem_Icc p.1 p.2)).trans (le_max_left _ _))
          (abs_nonneg _) hC
      have hint_pair_eval : ∀ (g : ℝ → ℝ), Continuous g →
          ∫ x, ∫ y, b (sphereDot x y) * g (sphereDot x y) ∂μ ∂μ = ∫ t, b t * g t ∂ν := fun g hg => by
        have hmul_m : Measurable (fun t => b t * g t) := hb_meas.mul hg.measurable
        rw [← integral_prod _ (hint_pair_g g hg),
          ← integral_map continuous_sphereDot.measurable.aemeasurable hmul_m.aestronglyMeasurable,
          hlaw]
      have hI_g1 := (hint_pair_g (fun t => quadForm (Y k (t, 1, t)) v)
        (hqY_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_id)))).integral_prod_left
      have hI_g2 := (hint_pair_g (fun t => quadForm (Y k (1, t, t)) v)
        (hqY_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_id)))).integral_prod_left
      have hI_g3 := (hint_pair_g (fun t => quadForm (Y k (t, t, 1)) v)
        (hqY_cont.comp (continuous_id.prodMk (continuous_id.prodMk continuous_const)))).integral_prod_left
      rw [integral_add (int_add (int_add (integrable_const _) (hI_g1.const_mul _)) (hI_g2.const_mul _)) (hI_g3.const_mul _),
        integral_add (int_add (integrable_const _) (hI_g1.const_mul _)) (hI_g2.const_mul _),
        integral_add (integrable_const _) (hI_g1.const_mul _),
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        integral_const_mul, integral_const_mul, integral_const_mul] at hint_all
      dsimp only at hint_all
      rw [hint_pair_eval (fun t => quadForm (Y k (t, 1, t)) v)
          (hqY_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_id))),
        hint_pair_eval (fun t => quadForm (Y k (1, t, t)) v)
          (hqY_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_id))),
        hint_pair_eval (fun t => quadForm (Y k (t, t, 1)) v)
          (hqY_cont.comp (continuous_id.prodMk (continuous_id.prodMk continuous_const)))] at hint_all
      have hdiag : quadForm (Y k (1, 1, 1)) v = quadForm (S k (1, 1, 1)) v := by
        rw [hqS_avg 1 1 1]; ring
      have htwo : L * (∫ t, b t * quadForm (Y k (t, 1, t)) v ∂ν) +
          L * (∫ t, b t * quadForm (Y k (1, t, t)) v ∂ν) +
          L * (∫ t, b t * quadForm (Y k (t, t, 1)) v ∂ν) =
          ∫ u : Set.Icc (-1 : ℝ) s, quadForm (S k (u.1, u.1, 1)) v ∂σ0 := by
        rw [hσ0_int_ext (fun t => quadForm (S k (t, t, 1)) v)
          (hqS_cont.comp (continuous_id.prodMk (continuous_id.prodMk continuous_const)))]
        have hint_ν : ∀ (g : ℝ → ℝ), Continuous g → Integrable (fun t => b t * g t) ν := fun g hg => by
          obtain ⟨Bg, hBg⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
          refine Integrable.of_bound (hb_meas.mul hg.measurable).aestronglyMeasurable (C * max Bg 0) ?_
          filter_upwards [ae_iff.mpr hν_supp] with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb0 _)]
          exact mul_le_mul (hbC _) (le_trans (by simpa [Real.norm_eq_abs] using hBg t ht) (le_max_left _ _))
            (abs_nonneg _) hC
        have h1 := hint_ν (fun t => quadForm (Y k (t, 1, t)) v)
          (hqY_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_id)))
        have h2 := hint_ν (fun t => quadForm (Y k (1, t, t)) v)
          (hqY_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_id)))
        have h3 := hint_ν (fun t => quadForm (Y k (t, t, 1)) v)
          (hqY_cont.comp (continuous_id.prodMk (continuous_id.prodMk continuous_const)))
        have h12 : Integrable (fun t => b t * quadForm (Y k (t, 1, t)) v + b t * quadForm (Y k (1, t, t)) v) ν :=
          h1.add h2
        rw [← mul_add, ← mul_add, ← integral_add h1 h2, ← integral_add h12 h3]
        have heq_t : ∀ t, b t * quadForm (S k (t, t, 1)) v =
            (1 / 3 : ℝ) * (b t * quadForm (Y k (t, 1, t)) v + b t * quadForm (Y k (1, t, t)) v +
              b t * quadForm (Y k (t, t, 1)) v) := fun t => by
          rw [hqS_avg t t 1]; ring
        simp_rw [heq_t, integral_const_mul]; ring
      rw [hdiag] at hint_all; linarith
    let idxMat := Σ k : Fin (d + 1), Fin (d - k.1 + 1) × Fin (d - k.1 + 1)
    let e0 : (Fin d ⊕ idxMat) ≃ Fin (Fintype.card (Fin d ⊕ idxMat)) := Fintype.equivFin _
    let Φ0 : Set.Icc (-1 : ℝ) s → (Fin (Fintype.card (Fin d ⊕ idxMat)) → ℝ) := fun u i =>
      match e0.symm i with
      | Sum.inl j => P (j.1 + 1) u.1
      | Sum.inr ⟨k, r, c⟩ => S k (u.1, u.1, 1) r c
    have hΦ0_cont : Continuous Φ0 := by
      refine continuous_pi fun i => ?_; dsimp only [Φ0]
      cases h : e0.symm i with
      | inl j => exact (hP_cont (j.1 + 1)).comp continuous_subtype_val
      | inr q =>
        rcases q with ⟨k, r, c⟩
        exact ((continuous_apply c).comp ((continuous_apply r).comp
          ((hS_cont k).comp (continuous_subtype_val.prodMk (continuous_subtype_val.prodMk continuous_const)))))
    have : CompactSpace (Set.Icc (-1 : ℝ) s) := isCompact_iff_compactSpace.mp isCompact_Icc
    obtain ⟨x0, hx0_nn, hx0_mass, hx0_int⟩ := caratheodory_measure_compression σ0 Φ0 hΦ0_cont
    refine ⟨x0, 0, ⟨hx0_nn, fun _ => le_refl 0, ?_, ?_, ?_⟩, ?_⟩
    · intro a b'
      rw [hx0_mass, hσ0_mass]; simp only [Finsupp.sum_zero_index, add_zero]
      have hcalc : (1 / 3 : ℝ) * (3 * L) = L := by ring
      rw [hcalc]; exact h2x2_cont a b'
    · intro j
      have hj := hx0_int (e0 (Sum.inl j))
      simp only [Φ0, Equiv.symm_apply_apply] at hj
      rw [hj]; exact hpair_cont j
    · intro k v
      simp only [Finsupp.sum_zero_index, add_zero]
      have hx0_q : (x0.sum fun u c => c * quadForm (S k (u.1, u.1, 1)) v) =
          ∫ u : Set.Icc (-1 : ℝ) s, quadForm (S k (u.1, u.1, 1)) v ∂σ0 := by
        unfold quadForm
        have h1 : (x0.sum fun u c => c * ∑ r, ∑ col, v r * v col * S k (u.1, u.1, 1) r col) =
            ∑ r, ∑ col, v r * v col * (x0.sum fun u c => c * S k (u.1, u.1, 1) r col) := by
          unfold Finsupp.sum
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun col _ =>
            Finset.sum_congr rfl fun u _ => by ring
        have hint_entry : ∀ r col, Integrable (fun u : Set.Icc (-1 : ℝ) s =>
            v r * v col * S k (u.1, u.1, 1) r col) σ0 := fun r col => by
          have hc : Continuous (fun u : Set.Icc (-1 : ℝ) s => v r * v col * S k (u.1, u.1, 1) r col) :=
            continuous_const.mul ((continuous_apply col).comp ((continuous_apply r).comp
              ((hS_cont k).comp (continuous_subtype_val.prodMk (continuous_subtype_val.prodMk continuous_const)))))
          obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
          exact Integrable.of_bound hc.aestronglyMeasurable B (Filter.Eventually.of_forall fun u => hB u (Set.mem_univ u))
        rw [h1, integral_finsetSum Finset.univ fun r _ => integrable_finsetSum Finset.univ fun col _ => hint_entry r col]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [integral_finsetSum Finset.univ fun col _ => hint_entry r col]
        refine Finset.sum_congr rfl fun col _ => ?_
        rw [integral_const_mul]; congr 1
        have hrc := hx0_int (e0 (Sum.inr ⟨k, r, col⟩))
        simpa [Φ0] using hrc
      rw [hx0_q]; exact hmat_cont k v
    · rw [hx0_mass, hσ0_mass]; ring

/-! ### Part 5: Extended-real degree-`d` values and finite-degree infima -/

/-- Extended-real Bachoc–Vallentin degree-`d` primal supremum (`⊤` if unbounded above). -/
noncomputable def bvPrimalValE (s : ℝ) (d : ℕ) (P : ℕ → ℝ → ℝ)
    (S : ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ) : EReal :=
  sSup { v : EReal | ∃ x0 xD, BVPrimalFeasible s d P S x0 xD ∧
    v = ((1 + (1 / 3 : ℝ) * (x0.sum fun _ c => c) : ℝ) : EReal) }

/-- Extended-real Bachoc–Vallentin degree-`d` dual infimum (`⊤` if dual-infeasible). -/
noncomputable def bvDualValE (s : ℝ) (d : ℕ) (P : ℕ → ℝ → ℝ)
    (S : ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ) : EReal :=
  sInf { v : EReal | ∃ a b11 b12 b22 F, BVDualFeasible s d P S a b11 b12 b22 F ∧
    v = ((1 + (∑ j : Fin d, a j) + b11 +
      ∑ k : Fin (d + 1), traceInner (F k) (S k (1, 1, 1)) : ℝ) : EReal) }

/-- Real infimum over finite degrees `d` of the Bachoc–Vallentin primal supremum. -/
noncomputable def bvPrimalInf (s : ℝ) (P : ℕ → ℝ → ℝ)
    (S : ∀ d : ℕ, ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ) : ℝ :=
  (⨅ d : ℕ, bvPrimalValE s d P (S d)).toReal

/-- Real infimum over finite degrees `d` of the Bachoc–Vallentin dual infimum. -/
noncomputable def bvDualInf (s : ℝ) (P : ℕ → ℝ → ℝ)
    (S : ∀ d : ℕ, ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ) : ℝ :=
  (⨅ d : ℕ, bvDualValE s d P (S d)).toReal

/-- Weak duality in `EReal`: holds unconditionally at EVERY degree `d` (even if dual is infeasible). -/
theorem bv_weak_duality_ereal {s : ℝ} {d : ℕ} {P : ℕ → ℝ → ℝ}
    {S : ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ}
    (hS_herm : ∀ k p, (S k p).IsHermitian) :
    bvPrimalValE s d P S ≤ bvDualValE s d P S := by
  refine sSup_le ?_
  rintro _ ⟨x0, xD, hprimal, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨a, b11, b12, b22, F, hdual, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (bv_pairwise_duality hS_herm hprimal hdual)

/-- Sandwiched real bounds for `bvPrimalInf` and `bvDualInf`: if every degree `d` admits a
primal feasible solution of value `v_low` and at least one Delsarte polynomial exists, then
`v_low ≤ bvPrimalInf ≤ bvDualInf ≤ delsartePolyVal`. -/
theorem bvInf_bounds {s : ℝ} {P : ℕ → ℝ → ℝ} (hP0 : ∀ t, P 0 t = 1)
    {S : ∀ d : ℕ, ∀ k : Fin (d + 1), ℝ × ℝ × ℝ → Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ}
    (hS_herm : ∀ d k p, (S d k p).IsHermitian)
    {v_low : ℝ}
    (h_primal_all : ∀ d : ℕ, ∃ x0 xD, BVPrimalFeasible s d P (S d) x0 xD ∧
      1 + (1 / 3 : ℝ) * (x0.sum fun _ c => c) = v_low)
    (h_poly_ne : { v : ℝ | ∃ d a, IsDelsartePoly s P d a ∧
      v = ∑ j ∈ Finset.range (d + 1), a j }.Nonempty) :
    v_low ≤ bvPrimalInf s P S ∧
    bvPrimalInf s P S ≤ bvDualInf s P S ∧
    bvDualInf s P S ≤ delsartePolyVal s P := by
  have hP_ge : ∀ d : ℕ, (v_low : EReal) ≤ bvPrimalValE s d P (S d) := fun d => by
    obtain ⟨x0, xD, hp, hval⟩ := h_primal_all d
    exact le_sSup ⟨x0, xD, hp, by rw [hval]⟩
  have hP_le_D : ∀ d : ℕ, bvPrimalValE s d P (S d) ≤ bvDualValE s d P (S d) := fun d =>
    bv_weak_duality_ereal (hS_herm d)
  have hinf_P_ge : (v_low : EReal) ≤ ⨅ d : ℕ, bvPrimalValE s d P (S d) := le_iInf hP_ge
  have hinf_le : (⨅ d : ℕ, bvPrimalValE s d P (S d)) ≤ ⨅ d : ℕ, bvDualValE s d P (S d) :=
    iInf_mono hP_le_D
  have hD_le_poly : ∀ d a, IsDelsartePoly s P d a →
      (⨅ d' : ℕ, bvDualValE s d' P (S d')) ≤ ((∑ j ∈ Finset.range (d + 1), a j : ℝ) : EReal) := by
    intro d a ha
    obtain ⟨a', b11, b12, b22, F, hfeas, hobj⟩ := bv_dual_feasible_of_delsartePoly hP0 ha (S d)
    have h1 : bvDualValE s d P (S d) ≤ ((∑ j ∈ Finset.range (d + 1), a j : ℝ) : EReal) :=
      sInf_le ⟨a', b11, b12, b22, F, hfeas, by rw [hobj]⟩
    exact (iInf_le (fun d' => bvDualValE s d' P (S d')) d).trans h1
  obtain ⟨v0, d0, a0, ha0, rfl⟩ := h_poly_ne
  have hinf_D_le_v0 : (⨅ d : ℕ, bvDualValE s d P (S d)) ≤ ((∑ j ∈ Finset.range (d0 + 1), a0 j : ℝ) : EReal) :=
    hD_le_poly d0 a0 ha0
  have hinf_D_ne_top : (⨅ d : ℕ, bvDualValE s d P (S d)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hinf_D_le_v0
  have hinf_D_ne_bot : (⨅ d : ℕ, bvDualValE s d P (S d)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hinf_P_ge.trans hinf_le)
  have hinf_P_ne_top : (⨅ d : ℕ, bvPrimalValE s d P (S d)) ≠ ⊤ :=
    ne_top_of_le_ne_top hinf_D_ne_top hinf_le
  have hinf_P_ne_bot : (⨅ d : ℕ, bvPrimalValE s d P (S d)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hinf_P_ge
  refine ⟨?_, ?_, ?_⟩
  · unfold bvPrimalInf
    rw [← EReal.toReal_coe v_low]
    exact EReal.toReal_le_toReal hinf_P_ge (EReal.coe_ne_bot _) hinf_P_ne_top
  · unfold bvPrimalInf bvDualInf
    exact EReal.toReal_le_toReal hinf_le hinf_P_ne_bot hinf_D_ne_top
  · refine le_csInf ⟨_, d0, a0, ha0, rfl⟩ ?_
    rintro _ ⟨d, a, ha, rfl⟩
    unfold bvDualInf
    rw [← EReal.toReal_coe (∑ j ∈ Finset.range (d + 1), a j)]
    exact EReal.toReal_le_toReal (hD_le_poly d a ha) hinf_D_ne_bot (EReal.coe_ne_top _)

/-! ### Part 6: Concrete Bachoc–Vallentin polynomial blocks `Y_k^n` and `S_k^n` ([BV, §§2–3]) -/

/-- Surface area `ω_m = 2 π^{m/2} / Γ(m/2)` of the unit sphere `S^{m-1}` [BV, §2]. -/
noncomputable def sphereSurfaceArea (m : ℕ) : ℝ :=
  2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)

/-- Dimension `h_i^m = dim(Harm_i^m)` of homogeneous harmonic polynomials of degree `i`
in `m` variables [BV, §2]. -/
def harmonicDim (m i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then m
  else Nat.choose (m + i - 1) (m - 1) - Nat.choose (m + i - 3) (m - 1)

/-- Polynomial kernel
`Q_k^{n-1}(u, v, t) = ((1 - u^2)(1 - v^2))^{k/2} P_k^{n-1}((t - u v) / √((1 - u^2)(1 - v^2)))`
expanded explicitly as a polynomial in `(u, v, t)` using the parity of `P_k^{n-1}`
(Bachoc–Vallentin `arXiv:math/0608426v4`, Theorem 3.1). -/
noncomputable def bvQ (n k : ℕ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1),
    if (k - m) % 2 = 0 then
      (gegenbauerPoly (n - 1) k).coeff m *
        (p.2.2 - p.1 * p.2.1) ^ m * ((1 - p.1 ^ 2) * (1 - p.2.1 ^ 2)) ^ ((k - m) / 2)
    else 0

lemma continuous_bvQ (n k : ℕ) : Continuous (bvQ n k) := by
  unfold bvQ
  refine continuous_finsetSum _ fun m _ => ?_
  split_ifs
  · have c1 : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
    have c2 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
    have c3 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
    exact (continuous_const.mul ((c3.sub (c1.mul c2)).pow m)).mul
      (((continuous_const.sub (c1.pow 2)).mul (continuous_const.sub (c2.pow 2))).pow ((k - m) / 2))
  · exact continuous_const

lemma bvQ_swap (n k : ℕ) (u v t : ℝ) : bvQ n k (u, v, t) = bvQ n k (v, u, t) := by
  unfold bvQ
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · ring
  · rfl

lemma bvQ_diag_zero (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : bvQ n k (1, 1, 1) = 0 := by
  unfold bvQ
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_range] at hm
  split_ifs with hpar
  · by_cases hm0 : m = 0
    · subst hm0
      have hdiv : k / 2 ≠ 0 := by omega
      simp [zero_pow hdiv]
    · simp [zero_pow hm0]
  · rfl

/-- Diagonal normalization factor `λ_i^{n,k} = √((ω_n/ω_{n-1})(ω_{n+2k-1}/ω_{n+2k}) h_i^{n+2k})`
from Bachoc–Vallentin `arXiv:math/0608426v4`, Theorem 3.1. -/
noncomputable def bvLambdaOne (n k i : ℕ) : ℝ :=
  Real.sqrt ((sphereSurfaceArea n / sphereSurfaceArea (n - 1)) *
    (sphereSurfaceArea (n + 2 * k - 1) / sphereSurfaceArea (n + 2 * k)) *
    (harmonicDim (n + 2 * k) i : ℝ))

/-- Concrete unsymmetrized Bachoc–Vallentin polynomial matrix block `Y_k^n(u, v, t)` of size
`(d - k + 1) × (d - k + 1)` (Bachoc–Vallentin `arXiv:math/0608426v4`, Theorem 3.1, eq. (Y)):
`(Y_k^n)_{i,j}(u, v, t) = λ_i^{n,k} λ_j^{n,k} P_i^{n+2k}(u) P_j^{n+2k}(v) Q_k^{n-1}(u, v, t)`. -/
noncomputable def bvY (n d : ℕ) (k : Fin (d + 1)) (p : ℝ × ℝ × ℝ) :
    Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ :=
  Matrix.of fun i j =>
    bvLambdaOne n k.1 i.1 * bvLambdaOne n k.1 j.1 *
      gegenbauerEval (n + 2 * k.1) i.1 p.1 *
      gegenbauerEval (n + 2 * k.1) j.1 p.2.1 *
      bvQ n k.1 p

/-- The six `S_3`-permutations of a real triple `(u, v, t)`. -/
def permTriple (i : Fin 6) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  match i with
  | ⟨0, _⟩ => (p.1, p.2.1, p.2.2)
  | ⟨1, _⟩ => (p.1, p.2.2, p.2.1)
  | ⟨2, _⟩ => (p.2.1, p.1, p.2.2)
  | ⟨3, _⟩ => (p.2.1, p.2.2, p.1)
  | ⟨4, _⟩ => (p.2.2, p.1, p.2.1)
  | ⟨5, _⟩ => (p.2.2, p.2.1, p.1)

/-- Concrete symmetrized Bachoc–Vallentin polynomial matrix block `S_k^n(u, v, t)`
(Bachoc–Vallentin `arXiv:math/0608426v4`, Corollary / Theorem 3.2):
`S_k^n(u, v, t) = (1 / 6) ∑_{σ ∈ S_3} Y_k^n(σ(u, v, t))`. -/
noncomputable def bvS (n d : ℕ) (k : Fin (d + 1)) (p : ℝ × ℝ × ℝ) :
    Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ :=
  (1 / 6 : ℝ) • ∑ i : Fin 6, bvY n d k (permTriple i p)

lemma bvS_eq_avg (n d : ℕ) (k : Fin (d + 1)) (u v t : ℝ) :
    bvS n d k (u, v, t) =
      (1 / 6 : ℝ) •
        (bvY n d k (u, v, t) + bvY n d k (u, t, v) +
         bvY n d k (v, u, t) + bvY n d k (v, t, u) +
         bvY n d k (t, u, v) + bvY n d k (t, v, u)) := by
  simp only [bvS, Fin.sum_univ_six, permTriple]

lemma continuous_bvY (n d : ℕ) (k : Fin (d + 1)) : Continuous (bvY n d k) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun p : ℝ × ℝ × ℝ =>
    bvLambdaOne n k.1 i.1 * bvLambdaOne n k.1 j.1 *
      (gegenbauerPoly (n + 2 * k.1) i.1).eval p.1 *
      (gegenbauerPoly (n + 2 * k.1) j.1).eval p.2.1 *
      bvQ n k.1 p)
  exact ((continuous_const.mul ((gegenbauerPoly (n + 2 * k.1) i.1).continuous.comp continuous_fst)).mul
    ((gegenbauerPoly (n + 2 * k.1) j.1).continuous.comp (continuous_fst.comp continuous_snd))).mul
    (continuous_bvQ n k.1)

lemma continuous_bvS (n d : ℕ) (k : Fin (d + 1)) : Continuous (bvS n d k) := by
  unfold bvS
  refine (continuous_const (y := (1 / 6 : ℝ))).smul (continuous_finsetSum _ fun i _ => ?_)
  refine (continuous_bvY n d k).comp ?_
  fin_cases i <;> exact (by change Continuous fun p : ℝ × ℝ × ℝ => _; dsimp only [permTriple]; fun_prop)

lemma bvY_swap_entry (n d : ℕ) (k : Fin (d + 1)) (u v t : ℝ) (i j : Fin (d - k.1 + 1)) :
    bvY n d k (u, v, t) j i = bvY n d k (v, u, t) i j := by
  simp only [bvY, Matrix.of_apply]
  rw [bvQ_swap n k.1 u v t]
  ring

lemma bvS_isHermitian (n d : ℕ) (k : Fin (d + 1)) (p : ℝ × ℝ × ℝ) :
    (bvS n d k p).IsHermitian := by
  rcases p with ⟨u, v, t⟩
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, bvS_eq_avg, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, bvY_swap_entry]
  ring

lemma bvS_sort3 (n d : ℕ) (k : Fin (d + 1)) (u v t : ℝ) :
    bvS n d k (sort3 u v t) = bvS n d k (u, v, t) := by
  rcases sort3_is_perm u v t with h | h | h | h | h | h <;> rw [h] <;>
    (ext i j; simp only [bvS_eq_avg, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring)

lemma bvS_diag_zero (n d : ℕ) (k : Fin (d + 1)) (hk : 1 ≤ k.1) :
    bvS n d k (1, 1, 1) = 0 := by
  ext i j
  simp only [bvS_eq_avg, bvY, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.zero_apply, bvQ_diag_zero n hk, mul_zero, add_zero, smul_zero]

end KissingSDP
