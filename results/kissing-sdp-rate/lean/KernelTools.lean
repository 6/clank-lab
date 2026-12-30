import Tail
import Density
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical & Geometric Tools for `thm:main`

Proves three self-contained analytical theorems used in Sections 3 and 4 of the paper:
1. `continuous_psd_uniform_approx`: Every continuous symmetric positive semidefinite kernel
   on a compact space is uniformly approximated within `δ²` by a finite sum of continuous
   rank-one kernels `∑ r, f_r(u) f_r(v)` (Section 3, continuous kernels).
2. `caratheodory_measure_compression`: Every finite positive Borel measure on a compact space
   can be replaced by a finitely supported nonnegative atomic measure preserving total mass
   and finitely many continuous integrals (Section 4, Carathéodory compression on `D_0, D`).
3. `delsartePolyVal_eq_delsarteVal`: Polynomials suffice for the spherical Delsarte infimum
   `D_n(s)` via the strictly feasible witness `((1+t)/2)^ℓ - 2((1+s)/2)^ℓ` and truncation
   (Section 4, reverse upper estimates).
-/

open MeasureTheory Filter Topology Real
open scoped BigOperators Matrix RealInnerProductSpace

namespace KissingSDP

/-! ### Part 1: Uniform approximation of continuous PSD kernels on compact spaces -/

/-- A kernel `H : K × K → ℝ` is symmetric positive semidefinite if it is symmetric and every
finite principal quadratic form `∑ i, ∑ j, c i * c j * H (x i, x j)` is nonnegative. -/
def IsPSDKernel {K : Type*} (H : K × K → ℝ) : Prop :=
  (∀ u v, H (u, v) = H (v, u)) ∧
  (∀ (m : ℕ) (x : Fin m → K) (c : Fin m → ℝ),
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * H (x i, x j))

lemma isPSDKernel_diag_nonneg {K : Type*} {H : K × K → ℝ} (hH : IsPSDKernel H) (u : K) :
    0 ≤ H (u, u) := by
  have h := hH.2 1 (fun _ => u) (fun _ => 1)
  simpa using h

lemma isPSDKernel_dist_nonneg {K : Type*} {H : K × K → ℝ} (hH : IsPSDKernel H) (u v : K) :
    0 ≤ H (u, u) + H (v, v) - 2 * H (u, v) := by
  have h := hH.2 2 ![u, v] ![1, -1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  rw [hH.1 v u] at h
  linarith

lemma isPSDKernel_cauchy_schwarz {K : Type*} {H : K × K → ℝ} (hH : IsPSDKernel H) (u v : K) :
    H (u, v) ^ 2 ≤ H (u, u) * H (v, v) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * H (u, u) + 2 * t * H (u, v) + H (v, v) := by
    intro t
    have h := hH.2 2 ![u, v] ![t, 1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
    rw [hH.1 v u] at h
    linarith
  have hu := isPSDKernel_diag_nonneg hH u
  have hv := isPSDKernel_diag_nonneg hH v
  by_cases hu0 : H (u, u) = 0
  · have h1 : ∀ t : ℝ, 0 ≤ 2 * t * H (u, v) + H (v, v) := fun t => by
      have := hquad t; rw [hu0] at this; linarith
    have huv0 : H (u, v) = 0 := by
      by_contra hne
      have := h1 (-(H (v, v) + 1) / (2 * H (u, v)))
      have hcalc : 2 * (-(H (v, v) + 1) / (2 * H (u, v))) * H (u, v) = -(H (v, v) + 1) := by
        field_simp [hne]
      linarith
    rw [huv0, hu0]; norm_num
  · have hupos : 0 < H (u, u) := lt_of_le_of_ne hu (Ne.symm hu0)
    have hspec := hquad (-H (u, v) / H (u, u))
    have hcalc : (-H (u, v) / H (u, u)) ^ 2 * H (u, u) +
        2 * (-H (u, v) / H (u, u)) * H (u, v) + H (v, v) =
        (H (u, u) * H (v, v) - H (u, v) ^ 2) / H (u, u) := by
      field_simp [hupos.ne']; ring
    rw [hcalc, div_nonneg_iff] at hspec
    rcases hspec with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- **Continuous PSD kernel uniform approximation (Section 3, lines 225–231).**
For any continuous symmetric PSD kernel `H` on a compact space `K` and any `δ > 0`,
there exist finitely many continuous functions `f_1, ..., f_m : K → ℝ` such that
`|H(u, v) - ∑_r f_r(u) f_r(v)| ≤ δ²` for all `u, v ∈ K`. -/
theorem continuous_psd_uniform_approx {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {H : K × K → ℝ} (hH_cont : Continuous H) (hH_psd : IsPSDKernel H)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (f : Fin m → K → ℝ), (∀ r, Continuous (f r)) ∧
      ∀ u v : K, |H (u, v) - ∑ r : Fin m, f r u * f r v| ≤ δ ^ 2 := by
  classical
  -- Step 1: Compactness gives a finite δ-net in the kernel pseudometric.
  let U : K → Set K := fun u₀ => { u : K | H (u, u) + H (u₀, u₀) - 2 * H (u, u₀) < δ ^ 2 }
  have hU_open : ∀ u₀, IsOpen (U u₀) := fun u₀ => by
    have hcont : Continuous (fun u : K => H (u, u) + H (u₀, u₀) - 2 * H (u, u₀)) :=
      ((hH_cont.comp (continuous_id.prodMk continuous_id)).add continuous_const).sub
        (continuous_const.mul (hH_cont.comp (continuous_id.prodMk continuous_const)))
    exact isOpen_lt hcont continuous_const
  have hU_cover : (Set.univ : Set K) ⊆ ⋃ u₀ : K, U u₀ := by
    intro u _
    refine Set.mem_iUnion.mpr ⟨u, ?_⟩
    show H (u, u) + H (u, u) - 2 * H (u, u) < δ ^ 2
    have : H (u, u) + H (u, u) - 2 * H (u, u) = 0 := by ring
    rw [this]; positivity
  obtain ⟨F, hF_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  -- Enumerate F by Fin m.
  let m := Fintype.card F
  let eF : Fin m ≃ F := (Fintype.equivFin F).symm
  let pts : Fin m → K := fun i => (eF i).1
  have hnet : ∀ u : K, ∃ i : Fin m, H (u, u) + H (pts i, pts i) - 2 * H (u, pts i) < δ ^ 2 := by
    intro u
    have hu : u ∈ ⋃ u₀ ∈ F, U u₀ := hF_cover (Set.mem_univ u)
    obtain ⟨u₀, hu₀F, huU⟩ := Set.mem_iUnion₂.mp hu
    refine ⟨eF.symm ⟨u₀, hu₀F⟩, ?_⟩
    simpa [pts, U] using huU
  -- Step 2: Spectral decomposition of the finite Gram matrix G_{ij} = H(pts i, pts j).
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => H (pts i, pts j)
  have hG_herm : G.IsHermitian := by
    ext i j; simp [G, hH_psd.1]
  let b := hG_herm.eigenvectorBasis
  let ev := hG_herm.eigenvalues
  have hev_nn : ∀ r : Fin m, 0 ≤ ev r := by
    intro r
    have hmul := hG_herm.mulVec_eigenvectorBasis r
    have hnorm1 : ∑ i : Fin m, (b r i) ^ 2 = 1 := by
      have h := (orthonormal_iff_ite.mp b.orthonormal) r r
      simp only [↓reduceIte] at h
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [dotProduct, sq] using h
    have hquad : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, b r i * b r j * H (pts i, pts j) :=
      hH_psd.2 m pts (fun i => b r i)
    have hval : ∑ i : Fin m, ∑ j : Fin m, b r i * b r j * H (pts i, pts j) = ev r := by
      have h1 : ∀ i, ∑ j : Fin m, b r i * b r j * H (pts i, pts j) =
          b r i * (G *ᵥ ⇑(b r)) i := fun i => by
        simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h1' : ∀ i, ∑ j : Fin m, b r i * b r j * H (pts i, pts j) = b r i * (ev r * b r i) := fun i => by
        rw [h1 i, hmul]; simp [Pi.smul_apply, smul_eq_mul, ev, b]
      simp_rw [h1']
      have h2 : ∑ i : Fin m, b r i * (ev r * b r i) = ev r * ∑ i : Fin m, (b r i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2, hnorm1, mul_one]
    linarith
  -- Step 3: For every u ∈ K, h_u(i) = H(u, pts i) is orthogonal to ker(G).
  have hker_orth : ∀ (u : K) (r : Fin m), ev r = 0 → ∑ i : Fin m, b r i * H (u, pts i) = 0 := by
    intro u r hr0
    have hquad_zero : ∑ i : Fin m, ∑ j : Fin m, b r i * b r j * H (pts i, pts j) = 0 := by
      have hmul := hG_herm.mulVec_eigenvectorBasis r
      have h1 : ∀ i, ∑ j : Fin m, b r i * b r j * H (pts i, pts j) =
          b r i * (G *ᵥ ⇑(b r)) i := fun i => by
        simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h1' : ∀ i, ∑ j : Fin m, b r i * b r j * H (pts i, pts j) = 0 := fun i => by
        rw [h1 i, hmul]; simp [ev] at hr0; simp [hr0]
      simp_rw [h1', Finset.sum_const_zero]
    have htest : ∀ t : ℝ, 0 ≤ H (u, u) + 2 * t * (∑ i : Fin m, b r i * H (u, pts i)) := by
      intro t
      let x : Fin (m + 1) → K := Fin.cons u pts
      let c : Fin (m + 1) → ℝ := Fin.cons 1 (fun i => t * b r i)
      have h0 := hH_psd.2 (m + 1) x c
      simp only [Fin.sum_univ_succ, x, c, Fin.cons_zero, Fin.cons_succ, one_mul, mul_one] at h0
      have hsym : ∑ j : Fin m, t * b r j * H (pts j, u) =
          t * ∑ j : Fin m, b r j * H (u, pts j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [hH_psd.1 (pts j) u]; ring
      have hsym2 : ∑ j : Fin m, t * b r j * H (u, pts j) =
          t * ∑ j : Fin m, b r j * H (u, pts j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hdbl : ∑ i : Fin m, ∑ j : Fin m, t * b r i * (t * b r j) * H (pts i, pts j) =
          t ^ 2 * ∑ i : Fin m, ∑ j : Fin m, b r i * b r j * H (pts i, pts j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h_split : ∑ i : Fin m, (t * b r i * H (pts i, u) +
          ∑ j : Fin m, t * b r i * (t * b r j) * H (pts i, pts j)) =
          (∑ i : Fin m, t * b r i * H (pts i, u)) +
          (∑ i : Fin m, ∑ j : Fin m, t * b r i * (t * b r j) * H (pts i, pts j)) :=
        Finset.sum_add_distrib
      rw [h_split, hsym, hsym2, hdbl, hquad_zero, mul_zero, add_zero] at h0
      linarith
    by_contra hne
    set S := ∑ i : Fin m, b r i * H (u, pts i)
    have h1 := htest (-(H (u, u) + 1) / (2 * S))
    have hcalc : 2 * (-(H (u, u) + 1) / (2 * S)) * S = -(H (u, u) + 1) := by field_simp [hne]
    linarith
  -- Step 4: Define the m continuous feature functions f r u = (if ev r = 0 then 0 else 1/√(ev r)) * ∑_i b r i * H(u, pts i).
  let f : Fin m → K → ℝ := fun r u =>
    (if ev r = 0 then 0 else 1 / Real.sqrt (ev r)) * ∑ i : Fin m, b r i * H (u, pts i)
  have hf_cont : ∀ r, Continuous (f r) := fun r =>
    continuous_const.mul (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (hH_cont.comp (continuous_id.prodMk continuous_const)))
  -- Pseudoinverse coefficients c_u(i) = ∑_r (if ev r = 0 then 0 else (1/ev r) * (∑_j b r j H(u, pts j))) * b r i.
  let coeff : K → Fin m → ℝ := fun u i =>
    ∑ r : Fin m, (if ev r = 0 then 0 else (∑ j : Fin m, b r j * H (u, pts j)) / ev r) * b r i
  -- Key identity 1: G *ᵥ (coeff u) = h_u, i.e., ∑_j H(pts i, pts j) * coeff u j = H(u, pts i).
  have hGc : ∀ (u : K) (i : Fin m), ∑ j : Fin m, H (pts i, pts j) * coeff u j = H (u, pts i) := by
    intro u i
    -- Expand hu = (fun j => H (u, pts j)) in the orthonormal basis b.
    let hu : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j => H (u, pts j))
    have h_repr := b.sum_repr' hu
    have h_coord := congr_fun (congr_arg WithLp.ofLp h_repr) i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hu] at h_coord
    have h_inner : ∀ r : Fin m, ⟪b r, hu⟫ = ∑ j : Fin m, b r j * H (u, pts j) := fun r => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, hu, mul_comm]
    -- Compute (G *ᵥ coeff u) i = ∑_r (if ev r = 0 then 0 else ⟪b r, hu⟫ / ev r) * (G *ᵥ b r) i.
    have h_lhs : ∑ j : Fin m, H (pts i, pts j) * coeff u j =
        ∑ r : Fin m, (if ev r = 0 then 0 else (∑ j : Fin m, b r j * H (u, pts j)) / ev r) *
          (ev r * b r i) := by
      simp_rw [coeff, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hmul := congr_fun (hG_herm.mulVec_eigenvectorBasis r) i
      simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hmul
      rw [← hmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h_lhs, ← h_coord]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [h_inner r]
    by_cases hr : ev r = 0
    · rw [if_pos hr, zero_mul, hker_orth u r hr, zero_mul]
    · rw [if_neg hr]; field_simp [hr]
  -- Key identity 2: ∑_r f r u * f r v = ∑_i coeff u i * H(v, pts i) = ∑_i ∑_j coeff u i * coeff v j * H(pts i, pts j).
  have hf_sum_eq : ∀ u v : K,
      ∑ r : Fin m, f r u * f r v = ∑ i : Fin m, coeff u i * H (v, pts i) := by
    intro u v
    have h_rhs : ∑ i : Fin m, coeff u i * H (v, pts i) =
        ∑ r : Fin m, (if ev r = 0 then 0 else (∑ j : Fin m, b r j * H (u, pts j)) / ev r) *
          (∑ i : Fin m, b r i * H (v, pts i)) := by
      simp_rw [coeff, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h_rhs]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [f]
    by_cases hr : ev r = 0
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      have hpos : 0 < ev r := lt_of_le_of_ne (hev_nn r) (Ne.symm hr)
      have hsq' : Real.sqrt (ev r) ^ 2 = ev r := Real.sq_sqrt hpos.le
      have hsq_ne : Real.sqrt (ev r) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hr, hsq_ne]
      rw [hsq']; ring
  have hf_gram_eq : ∀ u v : K,
      ∑ i : Fin m, coeff u i * H (v, pts i) =
        ∑ i : Fin m, ∑ j : Fin m, coeff u i * coeff v j * H (pts i, pts j) := by
    intro u v
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hGc v i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Step 5: The residual kernel R(u, v) = H(u, v) - ∑_r f r u * f r v is PSD and has diagonal < δ².
  let R : K × K → ℝ := fun p => H p - ∑ r : Fin m, f r p.1 * f r p.2
  have hR_psd : IsPSDKernel R := by
    refine ⟨fun u v => by
        simp only [R, hH_psd.1 u v]
        congr 1; exact Finset.sum_congr rfl fun r _ => mul_comm _ _,
      fun k x a => ?_⟩
    -- Express ∑_p ∑_q a_p a_q R(x_p, x_q) as a PSD quadratic form of H on Fin (k + m).
    let y : Fin (k + m) → K := Fin.append x pts
    let w : Fin (k + m) → ℝ := Fin.append a (fun i => -(∑ p : Fin k, a p * coeff (x p) i))
    have h0 := hH_psd.2 (k + m) y w
    have hsplit_sum : ∀ (g : Fin (k + m) → ℝ),
        ∑ idx : Fin (k + m), g idx =
          (∑ p : Fin k, g (Fin.castAdd m p)) + (∑ i : Fin m, g (Fin.natAdd k i)) :=
      fun g => Fin.sum_univ_add g
    have hy1 : ∀ p : Fin k, y (Fin.castAdd m p) = x p := fun p => Fin.append_left x pts p
    have hy2 : ∀ i : Fin m, y (Fin.natAdd k i) = pts i := fun i => Fin.append_right x pts i
    have hw1 : ∀ p : Fin k, w (Fin.castAdd m p) = a p := fun p => Fin.append_left a _ p
    have hw2 : ∀ i : Fin m, w (Fin.natAdd k i) = -(∑ p : Fin k, a p * coeff (x p) i) :=
      fun i => Fin.append_right a _ i
    -- Expand h0 into 4 blocks.
    have hexpand : ∑ idx₁ : Fin (k + m), ∑ idx₂ : Fin (k + m), w idx₁ * w idx₂ * H (y idx₁, y idx₂) =
        ∑ p : Fin k, ∑ q : Fin k, a p * a q * R (x p, x q) := by
      simp_rw [hsplit_sum, hy1, hy2, hw1, hw2]
      have hB1 : ∑ p : Fin k, ∑ i : Fin m, a p * (-(∑ q : Fin k, a q * coeff (x q) i)) * H (x p, pts i) =
          -(∑ p : Fin k, ∑ q : Fin k, a p * a q * (∑ r : Fin m, f r (x p) * f r (x q))) := by
        have h1 : ∀ p : Fin k, ∑ i : Fin m, a p * (-(∑ q : Fin k, a q * coeff (x q) i)) * H (x p, pts i) =
            -(∑ q : Fin k, a p * a q * ∑ i : Fin m, coeff (x q) i * H (x p, pts i)) := fun p => by
          rw [← Finset.sum_neg_distrib]
          have : ∀ i : Fin m, a p * (-(∑ q : Fin k, a q * coeff (x q) i)) * H (x p, pts i) =
              ∑ q : Fin k, -(a p * a q * (coeff (x q) i * H (x p, pts i))) := fun i => by
            simp only [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun q _ => by ring
          simp_rw [this]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        simp_rw [h1, Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [← hf_sum_eq (x q) (x p)]
        congr 1; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
      have hB2 : ∑ i : Fin m, ∑ q : Fin k, (-(∑ p : Fin k, a p * coeff (x p) i)) * a q * H (pts i, x q) =
          -(∑ p : Fin k, ∑ q : Fin k, a p * a q * (∑ r : Fin m, f r (x p) * f r (x q))) := by
        have hswap : ∑ i : Fin m, ∑ q : Fin k, (-(∑ p : Fin k, a p * coeff (x p) i)) * a q * H (pts i, x q) =
            ∑ q : Fin k, ∑ i : Fin m, a q * (-(∑ p : Fin k, a p * coeff (x p) i)) * H (x q, pts i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hH_psd.1 (pts i) (x q)]; ring
        rw [hswap, hB1]
      have hB3 : ∑ i : Fin m, ∑ j : Fin m,
          (-(∑ p : Fin k, a p * coeff (x p) i)) * (-(∑ q : Fin k, a q * coeff (x q) j)) *
            H (pts i, pts j) =
          ∑ p : Fin k, ∑ q : Fin k, a p * a q * (∑ r : Fin m, f r (x p) * f r (x q)) := by
        have h1 : ∀ i j : Fin m,
            (-(∑ p : Fin k, a p * coeff (x p) i)) * (-(∑ q : Fin k, a q * coeff (x q) j)) *
              H (pts i, pts j) =
            ∑ p : Fin k, ∑ q : Fin k, a p * a q * (coeff (x p) i * coeff (x q) j * H (pts i, pts j)) := by
          intro i j
          rw [neg_mul_neg, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by ring
        simp_rw [h1]
        calc ∑ i : Fin m, ∑ j : Fin m, ∑ p : Fin k, ∑ q : Fin k,
              a p * a q * (coeff (x p) i * coeff (x q) j * H (pts i, pts j))
            = ∑ i : Fin m, ∑ p : Fin k, ∑ q : Fin k, ∑ j : Fin m,
              a p * a q * (coeff (x p) i * coeff (x q) j * H (pts i, pts j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ p : Fin k, ∑ q : Fin k, ∑ i : Fin m, ∑ j : Fin m,
              a p * a q * (coeff (x p) i * coeff (x q) j * H (pts i, pts j)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ p : Fin k, ∑ q : Fin k, a p * a q * (∑ r : Fin m, f r (x p) * f r (x q)) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              rw [hf_sum_eq (x p) (x q), hf_gram_eq (x p) (x q), Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hB1, hB2, hB3]
      have hR_sum : ∑ p : Fin k, ∑ q : Fin k, a p * a q * R (x p, x q) =
          (∑ p : Fin k, ∑ q : Fin k, a p * a q * H (x p, x q)) -
          (∑ p : Fin k, ∑ q : Fin k, a p * a q * ∑ r : Fin m, f r (x p) * f r (x q)) := by
        simp only [R, mul_sub, Finset.sum_sub_distrib]
      rw [hR_sum]; ring
    linarith
  have hR_diag : ∀ u : K, R (u, u) ≤ δ ^ 2 := by
    intro u
    obtain ⟨i₀, hi₀⟩ := hnet u
    -- Show R(u, u) ≤ H(u, u) + H(pts i₀, pts i₀) - 2 H(u, pts i₀) using PSD on (pts, u) with (coeff u - e_{i₀}).
    let d : Fin m → ℝ := fun i => coeff u i - if i = i₀ then 1 else 0
    have h_d_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, d i * d j * H (pts i, pts j) :=
      hH_psd.2 m pts d
    have h_expand : ∑ i : Fin m, ∑ j : Fin m, d i * d j * H (pts i, pts j) =
        (H (u, u) + H (pts i₀, pts i₀) - 2 * H (u, pts i₀)) - R (u, u) := by
      have hterm : ∀ i j : Fin m, d i * d j * H (pts i, pts j) =
          coeff u i * coeff u j * H (pts i, pts j) -
          coeff u i * (if j = i₀ then 1 else 0) * H (pts i, pts j) -
          (if i = i₀ then 1 else 0) * coeff u j * H (pts i, pts j) +
          (if i = i₀ then 1 else 0) * (if j = i₀ then 1 else 0) * H (pts i, pts j) := fun i j => by
        simp only [d]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin m, ∑ j : Fin m, coeff u i * coeff u j * H (pts i, pts j) =
          ∑ r : Fin m, f r u * f r u := by rw [← hf_gram_eq, ← hf_sum_eq]
      have h2 : ∑ i : Fin m, ∑ j : Fin m, coeff u i * (if j = i₀ then 1 else 0) * H (pts i, pts j) =
          H (u, pts i₀) := by
        have : ∀ i : Fin m, ∑ j : Fin m, coeff u i * (if j = i₀ then 1 else 0) * H (pts i, pts j) =
            H (pts i₀, pts i) * coeff u i := fun i => by
          rw [Finset.sum_eq_single i₀]
          · simp [hH_psd.1 (pts i) (pts i₀)]; ring
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        simp_rw [this]; exact hGc u i₀
      have h3 : ∑ i : Fin m, ∑ j : Fin m, (if i = i₀ then 1 else 0) * coeff u j * H (pts i, pts j) =
          H (u, pts i₀) := by
        rw [Finset.sum_eq_single i₀]
        · simp only [↓reduceIte, one_mul]
          have : ∑ j : Fin m, coeff u j * H (pts i₀, pts j) = ∑ j : Fin m, H (pts i₀, pts j) * coeff u j :=
            Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [this, hGc u i₀]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have h4 : ∑ i : Fin m, ∑ j : Fin m,
          (if i = i₀ then 1 else 0) * (if j = i₀ then 1 else 0) * H (pts i, pts j) =
          H (pts i₀, pts i₀) := by
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [h1, h2, h3, h4]
      simp only [R]; ring
    linarith
  refine ⟨m, f, hf_cont, fun u v => ?_⟩
  change |R (u, v)| ≤ δ ^ 2
  have hcs := isPSDKernel_cauchy_schwarz hR_psd u v
  have hdu := hR_diag u
  have hdv := hR_diag v
  have hdu0 := isPSDKernel_diag_nonneg hR_psd u
  have hdv0 := isPSDKernel_diag_nonneg hR_psd v
  have hsq : |R (u, v)| ^ 2 ≤ (δ ^ 2) ^ 2 := by
    rw [sq_abs]
    calc R (u, v) ^ 2 ≤ R (u, u) * R (v, v) := hcs
      _ ≤ δ ^ 2 * δ ^ 2 := mul_le_mul hdu hdv hdv0 (by positivity)
      _ = (δ ^ 2) ^ 2 := (sq _).symm
  nlinarith [sq_nonneg (|R (u, v)| - δ ^ 2), abs_nonneg (R (u, v)), sq_nonneg δ]

/-- Positivity of a bounded linear functional on `C(K × K, ℝ)` passes from continuous rank-one
kernels `f(u) f(v)` to all continuous PSD kernels `H(u, v)`. -/
theorem psd_functional_nonneg_of_rank_one {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (Λ : (K × K → ℝ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hΛ_add : ∀ F G, Continuous F → Continuous G → Λ (fun p => F p + G p) = Λ F + Λ G)
    (hΛ_sub : ∀ F G, Continuous F → Continuous G → Λ (fun p => F p - G p) = Λ F - Λ G)
    (hΛ_bd : ∀ F, Continuous F → ∀ C, (∀ p, |F p| ≤ C) → |Λ F| ≤ M * C)
    (hΛ_rank1 : ∀ f : K → ℝ, Continuous f → 0 ≤ Λ (fun p => f p.1 * f p.2))
    {H : K × K → ℝ} (hH_cont : Continuous H) (hH_psd : IsPSDKernel H) :
    0 ≤ Λ H := by
  by_contra hneg
  push Not at hneg
  set ε : ℝ := -Λ H
  have hε : 0 < ε := by linarith
  set δ : ℝ := Real.sqrt (ε / (2 * (M + 1)))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ2 : δ ^ 2 = ε / (2 * (M + 1)) := Real.sq_sqrt (by positivity)
  obtain ⟨m, f, hf_cont, happrox⟩ := continuous_psd_uniform_approx hH_cont hH_psd hδ
  let S : K × K → ℝ := fun p => ∑ r : Fin m, f r p.1 * f r p.2
  have hS_cont : Continuous S :=
    continuous_finset_sum _ fun r _ =>
      ((hf_cont r).comp continuous_fst).mul ((hf_cont r).comp continuous_snd)
  have hΛ_S : 0 ≤ Λ S := by
    have hrec : ∀ (T : Finset (Fin m)),
        0 ≤ Λ (fun p => ∑ r ∈ T, f r p.1 * f r p.2) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        have h0 : |Λ (fun _ => (0 : ℝ))| ≤ M * 0 :=
          hΛ_bd (fun _ => 0) continuous_const 0 (fun _ => by simp)
        rw [mul_zero] at h0
        have : Λ (fun _ => (0 : ℝ)) = 0 := abs_nonpos_iff.mp h0
        simpa using this.ge
      | @insert a s ha ih =>
        have h_eq : (fun p : K × K => ∑ r ∈ insert a s, f r p.1 * f r p.2) =
            fun p => f a p.1 * f a p.2 + ∑ r ∈ s, f r p.1 * f r p.2 := by
          ext p; exact Finset.sum_insert ha
        rw [h_eq]
        rw [hΛ_add (fun p => f a p.1 * f a p.2) (fun p => ∑ r ∈ s, f r p.1 * f r p.2)
          (((hf_cont a).comp continuous_fst).mul ((hf_cont a).comp continuous_snd))
          (continuous_finsetSum _ fun r _ =>
            ((hf_cont r).comp continuous_fst).mul ((hf_cont r).comp continuous_snd))]
        exact add_nonneg (hΛ_rank1 (f a) (hf_cont a)) ih
    exact hrec Finset.univ
  have hdiff_bd : |Λ H - Λ S| ≤ M * δ ^ 2 := by
    rw [← hΛ_sub H S hH_cont hS_cont]
    exact hΛ_bd (fun p => H p - S p) (hH_cont.sub hS_cont) (δ ^ 2) (fun p => happrox p.1 p.2)
  have h1 : M * δ ^ 2 ≤ ε / 2 := by
    rw [hδ2]
    have hM1 : 0 < M + 1 := by positivity
    have : M * (ε / (2 * (M + 1))) ≤ (M + 1) * (ε / (2 * (M + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hcalc : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by field_simp [hM1.ne']
    linarith
  have h2 : Λ S - Λ H ≤ M * δ ^ 2 := by linarith [(abs_le.mp hdiff_bd).1]
  linarith

/-! ### Part 2: Carathéodory compression of finite measures on compact spaces -/

/-- **Carathéodory compression (Section 4, line 269).**
For any compact space `K`, finite Borel measure `σ` on `K`, and continuous vector function
`Φ : K → (Fin N → ℝ)`, there exists a finitely supported nonnegative weight function
`w : K →₀ ℝ` with the same total mass and the same integral on every coordinate `Φ · i`. -/
theorem caratheodory_measure_compression {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (σ : Measure K) [IsFiniteMeasure σ]
    {N : ℕ} (Φ : K → (Fin N → ℝ)) (hΦ : Continuous Φ) :
    ∃ w : K →₀ ℝ, (∀ p, 0 ≤ w p) ∧
      w.sum (fun _ c => c) = (σ Set.univ).toReal ∧
      ∀ i : Fin N, w.sum (fun p c => c * Φ p i) = ∫ p, Φ p i ∂σ := by
  classical
  set M : ℝ := (σ Set.univ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  by_cases hM0 : M = 0
  · refine ⟨0, fun _ => le_refl 0, by simp [hM0], fun i => ?_⟩
    have hσ0 : σ Set.univ = 0 := (ENNReal.toReal_eq_zero_iff (σ Set.univ)).mp hM0 |>.resolve_right
      (measure_ne_top σ Set.univ)
    have hmeas0 : σ = 0 := Measure.measure_univ_eq_zero.mp hσ0
    simp [hmeas0]
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
  have hK_ne : Nonempty K := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : σ Set.univ = 0 := by
      have : (Set.univ : Set K) = ∅ := Set.univ_eq_empty_iff.mpr hne
      rw [this, measure_empty]
    exact hM0 (by simp [M, h0])
  let p₀ : K := Classical.arbitrary K
  let x : Fin N → ℝ := fun i => (∫ p, Φ p i ∂σ) / M
  let S : Set (Fin N → ℝ) := Φ '' Set.univ
  let C : Set (Fin N → ℝ) := convexHull ℝ S
  have hC_comp : IsCompact C := by
    -- By Carathéodory's theorem in Fin N → ℝ, C is the continuous image of stdSimplex (N+1) × K^(N+1).
    let Δ : Set (Fin (N + 1) → ℝ) :=
      { c | (∀ j, 0 ≤ c j) ∧ ∑ j : Fin (N + 1), c j = 1 }
    have hΔ_comp : IsCompact Δ := by
      have hsub : Δ ⊆ Set.pi Set.univ fun _ : Fin (N + 1) => Set.Icc (0 : ℝ) 1 := by
        intro c ⟨hc0, hcsum⟩ j _
        refine ⟨hc0 j, ?_⟩
        have hle := Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_univ j)
        linarith
      have hclosed : IsClosed Δ := by
        have h1 : IsClosed { c : Fin (N + 1) → ℝ | ∀ j, 0 ≤ c j } := by
          have : { c : Fin (N + 1) → ℝ | ∀ j, 0 ≤ c j } =
              ⋂ j : Fin (N + 1), { c | 0 ≤ c j } := by ext c; simp
          rw [this]
          exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
        have h2 : IsClosed { c : Fin (N + 1) → ℝ | ∑ j : Fin (N + 1), c j = 1 } :=
          isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
        exact h1.inter h2
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
    let imgMap : (Fin (N + 1) → ℝ) × (Fin (N + 1) → K) → (Fin N → ℝ) :=
      fun q => ∑ j : Fin (N + 1), q.1 j • Φ (q.2 j)
    have himg_cont : Continuous imgMap :=
      continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp continuous_fst).smul
          (hΦ.comp ((continuous_apply j).comp continuous_snd))
    have hC_eq : C = imgMap '' (Δ ×ˢ Set.univ) := by
      ext y
      constructor
      · intro hy
        obtain ⟨ι, hfin, z, w, hzS, haff, hw_pos, hw_sum, hw_eq⟩ :=
          eq_pos_convex_span_of_mem_convexHull hy
        have : Fintype ι := hfin
        have hcard : Fintype.card ι ≤ N + 1 := by
          have h := haff.card_le_finrank_succ
          have hsub : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ N := by
            have := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
            simpa [Module.finrank_pi] using this
          omega
        let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
        let emb : ι ↪ Fin (N + 1) :=
          e.toEmbedding.trans (Fin.castLEOrderEmb hcard).toEmbedding
        choose pt hpt using fun i : ι => hzS ⟨i, rfl⟩
        let c' : Fin (N + 1) → ℝ := fun j =>
          if h : ∃ i : ι, emb i = j then w h.choose else 0
        let pts' : Fin (N + 1) → K := fun j =>
          if h : ∃ i : ι, emb i = j then pt h.choose else p₀
        have hc'_emb : ∀ i : ι, c' (emb i) = w i := fun i => by
          have hex : ∃ i' : ι, emb i' = emb i := ⟨i, rfl⟩
          simp only [c', hex, ↓reduceDIte]
          congr 1; exact emb.injective hex.choose_spec
        have hpts'_emb : ∀ i : ι, pts' (emb i) = pt i := fun i => by
          have hex : ∃ i' : ι, emb i' = emb i := ⟨i, rfl⟩
          simp only [pts', hex, ↓reduceDIte]
          congr 1; exact emb.injective hex.choose_spec
        refine ⟨(c', pts'), ⟨⟨fun j => ?_, ?_⟩, Set.mem_univ _⟩, ?_⟩
        · dsimp only [c']; split_ifs with h
          · exact (hw_pos _).le
          · exact le_refl 0
        · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.sum_map]
            have heq1 : ∑ i : ι, c' (emb i) = ∑ i : ι, w i :=
              Finset.sum_congr rfl fun i _ => hc'_emb i
            rw [heq1]; convert hw_sum
          · intro j _ hj
            have hnot : ¬ ∃ i : ι, emb i = j := by
              rintro ⟨i, rfl⟩; exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
            simp [c', hnot]
        · dsimp only [imgMap]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.sum_map]
            have heq2 : ∑ i : ι, c' (emb i) • Φ (pts' (emb i)) = ∑ i : ι, w i • z i :=
              Finset.sum_congr rfl fun i _ => by rw [hc'_emb i, hpts'_emb i, (hpt i).2]
            rw [heq2]; convert hw_eq
          · intro j _ hj
            have hnot : ¬ ∃ i : ι, emb i = j := by
              rintro ⟨i, rfl⟩; exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
            simp [c', hnot]
      · rintro ⟨⟨c', pts'⟩, ⟨⟨hc0, hcsum⟩, _⟩, rfl⟩
        exact (convex_convexHull ℝ S).sum_mem (fun j _ => hc0 j) hcsum
          (fun j _ => subset_convexHull ℝ S ⟨pts' j, Set.mem_univ _, rfl⟩)
    rw [hC_eq]
    exact (hΔ_comp.prod isCompact_univ).image himg_cont
  have hC_closed : IsClosed C := hC_comp.isClosed
  have hC_conv : Convex ℝ C := convex_convexHull ℝ S
  have hx_mem : x ∈ C := by
    by_contra hx_not
    have hdisj : Disjoint ({x} : Set (Fin N → ℝ)) C :=
      Set.disjoint_singleton_left.mpr hx_not
    obtain ⟨ℓ, u, v, hu, huv, hv⟩ :=
      geometric_hahn_banach_compact_closed (convex_singleton x) isCompact_singleton
        hC_conv hC_closed hdisj
    let a : Fin N → ℝ := fun i => ℓ (Pi.single i 1)
    have hrepr : ∀ y : Fin N → ℝ, ℓ y = ∑ i : Fin N, a i * y i := fun y => by
      calc ℓ y = ℓ (∑ i : Fin N, Pi.single i (y i)) := by rw [Finset.univ_sum_single]
        _ = ∑ i : Fin N, ℓ (Pi.single i (y i)) := map_sum ℓ _ _
        _ = ∑ i : Fin N, a i * y i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : (Pi.single i (y i) : Fin N → ℝ) = y i • (Pi.single i 1 : Fin N → ℝ) := by
            rw [← Pi.single_smul, smul_eq_mul, mul_one]
          rw [h1, map_smul, smul_eq_mul, mul_comm]
    have hΦ_int : ∀ i : Fin N, Integrable (fun p => Φ p i) σ := fun i => by
      have hc : Continuous (fun p => Φ p i) := (continuous_apply i).comp hΦ
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact Integrable.of_bound hc.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun p => hB p (Set.mem_univ p))
    have h_ge : ∀ p : K, v ≤ ∑ i : Fin N, a i * Φ p i := fun p => by
      have hpC : Φ p ∈ C := subset_convexHull ℝ S ⟨p, Set.mem_univ p, rfl⟩
      rw [← hrepr (Φ p)]
      exact (hv (Φ p) hpC).le
    have h_int_ge : v * M ≤ ∫ p, ∑ i : Fin N, a i * Φ p i ∂σ := by
      calc v * M = ∫ _ : K, v ∂σ := by simp [M, Measure.real, mul_comm]
        _ ≤ ∫ p, ∑ i : Fin N, a i * Φ p i ∂σ :=
            integral_mono (integrable_const v)
              (integrable_finset_sum _ fun i _ => (hΦ_int i).const_mul (a i)) h_ge
    have h_int_eq : ∫ p, ∑ i : Fin N, a i * Φ p i ∂σ = M * ℓ x := by
      rw [integral_finsetSum Finset.univ (fun i _ => (hΦ_int i).const_mul (a i)),
        hrepr x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      simp only [x]
      field_simp [hM_pos.ne']
    have hlx : ℓ x < u := hu x (Set.mem_singleton x)
    nlinarith
  rw [mem_convexHull_iff_exists_fintype] at hx_mem
  obtain ⟨ι, hfin, c, z, hc_nn, hc_sum, hz_mem, hz_eq⟩ := hx_mem
  have : Fintype ι := hfin
  choose p hp using fun j : ι => (hz_mem j)
  let w : K →₀ ℝ := ∑ j : ι, Finsupp.single (p j) (M * c j)
  have hw_nn : ∀ q, 0 ≤ w q := fun q => by
    simp only [w, Finsupp.finset_sum_apply]
    exact Finset.sum_nonneg fun j _ => by
      rw [Finsupp.single_apply]
      split_ifs
      · exact mul_nonneg hM_pos.le (hc_nn j)
      · exact le_refl 0
  have hw_sum_fn : ∀ (g : K → ℝ), w.sum (fun q r => r * g q) = ∑ j : ι, M * c j * g (p j) := by
    intro g
    have hlin : ∀ (s : Finset ι),
        (∑ j ∈ s, Finsupp.single (p j) (M * c j)).sum (fun q r => r * g q) =
          ∑ j ∈ s, M * c j * g (p j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => zero_mul _)
          (fun _ _ _ => add_mul _ _ _), Finsupp.sum_single_index (zero_mul _), ih,
          Finset.sum_insert ha]
    exact hlin Finset.univ
  refine ⟨w, hw_nn, ?_, fun i => ?_⟩
  · have h1 := hw_sum_fn (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, ← Finset.mul_sum]
    have hcsum' : ∑ j : ι, c j = 1 := by convert hc_sum
    rw [hcsum', mul_one]
  · rw [hw_sum_fn (fun q => Φ q i)]
    have hcoord := congr_fun hz_eq i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x] at hcoord
    have h2 : ∑ j : ι, M * c j * Φ (p j) i = M * ∑ j : ι, c j * z j i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hp j).2]; ring
    have hcoord' : ∑ j : ι, c j * z j i = (∫ p, Φ p i ∂σ) / M := by convert hcoord
    rw [h2, hcoord']
    field_simp [hM_pos.ne']

/-! ### Part 3: Polynomials suffice for the spherical Delsarte infimum (Section 4, lines 282–287) -/

/-- A feasible Delsarte series in Salmon's normalization (Definition 2.1):
`a 0 = 1`, `a j ≥ 0`, `Summable a`, and `∑' j, a j * P j t ≤ 0` on `[-1, s]`. -/
def IsDelsarteSeries (s : ℝ) (P : ℕ → ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  a 0 = 1 ∧ (∀ j, 0 ≤ a j) ∧ Summable a ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) s, (∑' j : ℕ, a j * P j t) ≤ 0

/-- A feasible Delsarte polynomial of degree `≤ d`:
`a 0 = 1`, `a j ≥ 0`, `a j = 0` for `j > d`, and `∑ j ≤ d, a j * P j t ≤ 0` on `[-1, s]`. -/
def IsDelsartePoly (s : ℝ) (P : ℕ → ℝ → ℝ) (d : ℕ) (a : ℕ → ℝ) : Prop :=
  a 0 = 1 ∧ (∀ j, 0 ≤ a j) ∧ (∀ j > d, a j = 0) ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) s, (∑ j ∈ Finset.range (d + 1), a j * P j t) ≤ 0

/-- The spherical Delsarte bound `D_n(s)` (infimum of `g(1) = ∑' j, a j` over feasible series). -/
noncomputable def delsarteVal (s : ℝ) (P : ℕ → ℝ → ℝ) : ℝ :=
  sInf { v : ℝ | ∃ a, IsDelsarteSeries s P a ∧ v = ∑' j, a j }

/-- The polynomial Delsarte bound (infimum of `g(1)` over feasible polynomials). -/
noncomputable def delsartePolyVal (s : ℝ) (P : ℕ → ℝ → ℝ) : ℝ :=
  sInf { v : ℝ | ∃ d a, IsDelsartePoly s P d a ∧ v = ∑ j ∈ Finset.range (d + 1), a j }

/-- A kernel `H : K × K → ℝ` is symmetric positive semidefinite on a subset `S ⊆ K`. -/
def IsPSDKernelOn {K : Type*} (H : K × K → ℝ) (S : Set K) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, H (u, v) = H (v, u)) ∧
  (∀ (m : ℕ) (x : Fin m → K) (c : Fin m → ℝ), (∀ i, x i ∈ S) →
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * H (x i, x j))

lemma IsPSDKernel.on {K : Type*} {H : K × K → ℝ} (hH : IsPSDKernel H) (S : Set K) :
    IsPSDKernelOn H S :=
  ⟨fun u _ v _ => hH.1 u v, fun m x c _ => hH.2 m x c⟩

/-- Uniform finite-rank PSD approximation on a compact subset `S ⊆ K`. -/
theorem continuous_psd_uniform_approx_on {K : Type*} [TopologicalSpace K]
    {S : Set K} (hS : IsCompact S) {H : K × K → ℝ}
    (hH_cont : ContinuousOn H (S ×ˢ S)) (hH_psd : IsPSDKernelOn H S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (f : Fin N → S → ℝ), (∀ r, Continuous (f r)) ∧
      ∀ u v : S, |H (u.1, v.1) - ∑ r : Fin N, f r u * f r v| ≤ δ ^ 2 := by
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let H_sub : S × S → ℝ := fun p => H (p.1.1, p.2.1)
  have hcont_sub : Continuous H_sub :=
    hH_cont.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      (fun p => ⟨p.1.2, p.2.2⟩)
  have hpsd_sub : IsPSDKernel H_sub :=
    ⟨fun u v => hH_psd.1 u.1 u.2 v.1 v.2,
     fun m x c => hH_psd.2 m (fun i => (x i).1) c (fun i => (x i).2)⟩
  exact continuous_psd_uniform_approx hcont_sub hpsd_sub hδ

/-- **Existence of a strictly feasible Delsarte polynomial (Section 4, lines 283–286).**
For large `ℓ`, `((1+t)/2)^ℓ - 2((1+s)/2)^ℓ` has positive mean against `ν`, strictly negative
maximum on `[-1, s]`, and nonnegative positive-degree Gegenbauer coefficients (proved via
the Schur product expansion of `((1+x·y)/2)^ℓ`, PSD of `P_j(x·y)`, and orthogonality of `P_j`).
Normalizing by its mean yields a strictly feasible Delsarte polynomial. -/
theorem exists_strict_delsarte_poly {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (hν_supp : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hν_cap : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → 0 < (ν (Set.Icc a b)).toReal)
    {P : ℕ → ℝ → ℝ}
    (hP_cont : ∀ j, Continuous (P j))
    (hP0 : ∀ t, P 0 t = 1)
    (hP_one : ∀ j, P j 1 = 1)
    (hP_int : ∀ j, Integrable (P j) ν)
    (hP_orth : ∀ j k, j ≠ k → ∫ t, P j t * P k t ∂ν = 0)
    (hP_span : ∀ q : Polynomial ℝ, ∃ (d : ℕ) (b : ℕ → ℝ), (∀ j > d, b j = 0) ∧
      ∀ t, q.eval t = ∑ j ∈ Finset.range (d + 1), b j * P j t)
    (hP_psd : ∀ j, IsPSDKernel (fun p : Sphere n × Sphere n => P j (sphereDot p.1 p.2))) :
    ∃ (d : ℕ) (c : ℕ → ℝ) (η : ℝ), 0 < η ∧
      c 0 = 1 ∧ (∀ j, 0 ≤ c j) ∧ (∀ j > d, c j = 0) ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) s, (∑ j ∈ Finset.range (d + 1), c j * P j t) ≤ -η := by
  have hP_orth0 : ∀ j ≥ 1, ∫ t, P j t ∂ν = 0 := fun j hj => by
    have h := hP_orth j 0 (by omega)
    simpa [hP0] using h
  -- Step 1a: For every j, ∫ (P j)^2 dν > 0 (since P j 1 = 1 and ν charges every subinterval).
  have hP_sq_pos : ∀ j : ℕ, 0 < ∫ t, (P j t) ^ 2 ∂ν := by
    intro j
    have hcont_sq : Continuous (fun t => (P j t) ^ 2) := (hP_cont j).pow 2
    have h1_val : (P j 1) ^ 2 = 1 := by rw [hP_one j]; norm_num
    have hnhd : ∀ᶠ t in 𝓝 (1 : ℝ), (1 / 2 : ℝ) < (P j t) ^ 2 :=
      hcont_sq.continuousAt.eventually (by dsimp only; rw [h1_val]; exact Ioi_mem_nhds (by norm_num))
    rw [Metric.eventually_nhds_iff] at hnhd
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhd
    set a : ℝ := max (-1 : ℝ) (1 - δ / 2)
    have ha_ge : -1 ≤ a := le_max_left _ _
    have ha_lt : a < 1 := max_lt (by norm_num) (by linarith)
    have hcap := hν_cap a 1 ha_ge ha_lt (le_refl 1)
    have hint_sq : Integrable (fun t => (P j t) ^ 2) ν := by
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hcont_sq.continuousOn
      refine Integrable.of_bound hcont_sq.aestronglyMeasurable B ?_
      filter_upwards [ae_iff.mpr hν_supp] with t ht
      exact hB t ht
    have hset_ge : (1 / 2 : ℝ) * (ν (Set.Icc a 1)).toReal ≤ ∫ t in Set.Icc a 1, (P j t) ^ 2 ∂ν := by
      have hconst : (1 / 2 : ℝ) * (ν (Set.Icc a 1)).toReal = ∫ _ in Set.Icc a 1, (1 / 2 : ℝ) ∂ν := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν _)) hint_sq.integrableOn
        measurableSet_Icc fun t ht => ?_
      have hdist : dist t 1 < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
        have : 1 - δ / 2 ≤ t := (le_max_right _ _).trans ht.1
        linarith
      exact (hδ hdist).le
    have hle_full : ∫ t in Set.Icc a 1, (P j t) ^ 2 ∂ν ≤ ∫ t, (P j t) ^ 2 ∂ν :=
      setIntegral_le_integral hint_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hcap]
  -- Step 1b: For any continuous Φ on Sphere n and any continuous PSD kernel K,
  -- ∬ Φ(x) Φ(y) K(x, y) dμ dμ ≥ 0 (via psd_functional_nonneg_of_rank_one).
  have h_psd_bilinear_nn : ∀ (Φ : Sphere n → ℝ), Continuous Φ →
      ∀ (K : Sphere n × Sphere n → ℝ), Continuous K → IsPSDKernel K →
        0 ≤ ∫ p : Sphere n × Sphere n, Φ p.1 * Φ p.2 * K p ∂(μ.prod μ) := by
    intro Φ hΦ K hK_cont hK_psd
    obtain ⟨BΦ, hBΦ⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.continuousOn
    set B := max BΦ 0
    have hΦB : ∀ x, |Φ x| ≤ B := fun x =>
      (show |Φ x| ≤ BΦ by simpa [Real.norm_eq_abs] using hBΦ x (Set.mem_univ x)).trans (le_max_left _ _)
    have hint_of : ∀ (F : Sphere n × Sphere n → ℝ), Continuous F →
        Integrable (fun p : Sphere n × Sphere n => Φ p.1 * Φ p.2 * F p) (μ.prod μ) := fun F hF => by
      have hc : Continuous (fun p : Sphere n × Sphere n => Φ p.1 * Φ p.2 * F p) :=
        ((hΦ.comp continuous_fst).mul (hΦ.comp continuous_snd)).mul hF
      obtain ⟨BF, hBF⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact Integrable.of_bound hc.aestronglyMeasurable BF
        (Filter.Eventually.of_forall fun p => hBF p (Set.mem_univ p))
    refine psd_functional_nonneg_of_rank_one
      (fun F : Sphere n × Sphere n → ℝ => ∫ p : Sphere n × Sphere n, Φ p.1 * Φ p.2 * F p ∂(μ.prod μ))
      (sq_nonneg B) ?_ ?_ ?_ ?_ hK_cont hK_psd
    · intro F G hF hG
      simp_rw [mul_add]
      exact integral_add (hint_of F hF) (hint_of G hG)
    · intro F G hF hG
      simp_rw [mul_sub]
      exact integral_sub (hint_of F hF) (hint_of G hG)
    · intro F hF CF hCF
      calc |∫ p : Sphere n × Sphere n, Φ p.1 * Φ p.2 * F p ∂(μ.prod μ)|
          ≤ ∫ p : Sphere n × Sphere n, |Φ p.1 * Φ p.2 * F p| ∂(μ.prod μ) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Sphere n × Sphere n, B ^ 2 * CF ∂(μ.prod μ) := by
            refine integral_mono (hint_of F hF).norm (integrable_const _) fun p => ?_
            rw [abs_mul, abs_mul, sq]
            have h1 : |Φ p.1| * |Φ p.2| ≤ B * B :=
              mul_le_mul (hΦB p.1) (hΦB p.2) (abs_nonneg _) (le_max_right _ _)
            exact mul_le_mul h1 (hCF p) (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
        _ = B ^ 2 * CF := by simp
    · intro f hf
      have hint_f : Integrable (fun p : Sphere n × Sphere n => (Φ p.1 * f p.1) * (Φ p.2 * f p.2))
          (μ.prod μ) := by
        have hc : Continuous (fun p : Sphere n × Sphere n => (Φ p.1 * f p.1) * (Φ p.2 * f p.2)) :=
          ((hΦ.comp continuous_fst).mul (hf.comp continuous_fst)).mul
            ((hΦ.comp continuous_snd).mul (hf.comp continuous_snd))
        obtain ⟨BF, hBF⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
        exact Integrable.of_bound hc.aestronglyMeasurable BF
          (Filter.Eventually.of_forall fun p => hBF p (Set.mem_univ p))
      have hrew : (fun p : Sphere n × Sphere n => Φ p.1 * Φ p.2 * (f p.1 * f p.2)) =
          fun p => (Φ p.1 * f p.1) * (Φ p.2 * f p.2) := by ext p; ring
      rw [hrew, integral_prod _ hint_f]
      simp_rw [integral_const_mul, integral_mul_const]
      exact mul_self_nonneg _
  -- Step 1c: Schur product expansion shows ((1+t)/2)^ℓ has nonnegative Gegenbauer coefficients.
  have hpow_exp : ∀ ℓ : ℕ, ∃ (d : ℕ) (b : ℕ → ℝ), (∀ j, 0 ≤ b j) ∧ (∀ j > d, b j = 0) ∧
      ∀ t, ((1 + t) / 2) ^ ℓ = ∑ j ∈ Finset.range (d + 1), b j * P j t := by
    intro ℓ
    let q : Polynomial ℝ := ((Polynomial.C 1 + Polynomial.X) * Polynomial.C (2 : ℝ)⁻¹) ^ ℓ
    have hq_eval : ∀ t : ℝ, q.eval t = ((1 + t) / 2) ^ ℓ := fun t => by
      simp [q, div_eq_mul_inv]
    obtain ⟨d, b, hb_supp, hb_eq⟩ := hP_span q
    have hb_eq' : ∀ t, ((1 + t) / 2) ^ ℓ = ∑ j ∈ Finset.range (d + 1), b j * P j t := fun t => by
      rw [← hq_eval t, hb_eq t]
    refine ⟨d, b, ?_, hb_supp, hb_eq'⟩
    intro j
    by_cases hj : j ≤ d
    · -- Compute b j * ∫ (P j)^2 dν = ∫ ((1+t)/2)^ℓ * P j t dν ≥ 0
      have hint_prod : ∀ k : ℕ, Integrable (fun t => P k t * P j t) ν := fun k => by
        have hc : Continuous (fun t => P k t * P j t) := (hP_cont k).mul (hP_cont j)
        obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          hc.continuousOn
        refine Integrable.of_bound hc.aestronglyMeasurable B ?_
        filter_upwards [ae_iff.mpr hν_supp] with t ht
        exact hB t ht
      have hcoeff_eq : ∫ t, ((1 + t) / 2) ^ ℓ * P j t ∂ν = b j * ∫ t, (P j t) ^ 2 ∂ν := by
        simp_rw [hb_eq', Finset.sum_mul]
        have hsum_int : ∀ k ∈ Finset.range (d + 1),
            Integrable (fun t => b k * P k t * P j t) ν := fun k _ => by
          have : (fun t => b k * P k t * P j t) = fun t => b k * (P k t * P j t) := by ext t; ring
          rw [this]; exact (hint_prod k).const_mul (b k)
        rw [integral_finsetSum (Finset.range (d + 1)) hsum_int]
        rw [Finset.sum_eq_single j]
        · have : (fun t => b j * P j t * P j t) = fun t => b j * (P j t) ^ 2 := by ext t; ring
          rw [this, integral_const_mul]
        · intro k _ hkj
          have : (fun t => b k * P k t * P j t) = fun t => b k * (P k t * P j t) := by ext t; ring
          rw [this, integral_const_mul, hP_orth k j hkj, mul_zero]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      -- Schur product expansion of ((1 + sphereDot x y)/2)^ℓ on Sphere n
      let ϕ : Option (Fin n) → Sphere n → ℝ := fun α x =>
        match α with
        | none => (Real.sqrt 2)⁻¹
        | some r => (Real.sqrt 2)⁻¹ * x.1.ofLp r
      have hϕ_cont : ∀ α, Continuous (ϕ α) := fun α => by
        cases α with
        | none => exact continuous_const
        | some r =>
          have hcoord : Continuous (fun x : Sphere n => x.1.ofLp r) :=
            (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) r).comp continuous_subtype_val
          exact continuous_const.mul hcoord
      have hlin : ∀ x y : Sphere n, (1 + sphereDot x y) / 2 = ∑ α : Option (Fin n), ϕ α x * ϕ α y := by
        intro x y
        rw [Fintype.sum_option]
        have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hdot : sphereDot x y = ∑ r : Fin n, x.1.ofLp r * y.1.ofLp r := by
          change ⟪x.1, y.1⟫ = _
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun r _ => by simp [mul_comm]
        have hsome : ∑ r : Fin n, ϕ (some r) x * ϕ (some r) y = (2 : ℝ)⁻¹ * sphereDot x y := by
          rw [hdot, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [ϕ]
          calc (Real.sqrt 2)⁻¹ * x.1.ofLp r * ((Real.sqrt 2)⁻¹ * y.1.ofLp r)
              = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (x.1.ofLp r * y.1.ofLp r) := by ring
            _ = (2 : ℝ)⁻¹ * (x.1.ofLp r * y.1.ofLp r) := by rw [hsq2]
        rw [hsome]
        dsimp only [ϕ]
        rw [hsq2]; ring
      let Φ : (Fin ℓ → Option (Fin n)) → Sphere n → ℝ := fun σ x => ∏ m : Fin ℓ, ϕ (σ m) x
      have hΦ_cont : ∀ σ, Continuous (Φ σ) := fun σ =>
        continuous_finsetProd _ fun m _ => hϕ_cont (σ m)
      have hpow : ∀ x y : Sphere n,
          ((1 + sphereDot x y) / 2) ^ ℓ = ∑ σ : Fin ℓ → Option (Fin n), Φ σ x * Φ σ y := fun x y => by
        rw [hlin x y, Finset.sum_pow']
        have hpi : (Fintype.piFinset fun _ : Fin ℓ => (Finset.univ : Finset (Option (Fin n)))) =
            Finset.univ := by ext σ; simp
        rw [hpi]
        refine Finset.sum_congr rfl fun σ _ => ?_
        dsimp only [Φ]
        rw [Finset.prod_mul_distrib]
      have h_int_nn : 0 ≤ ∫ t, ((1 + t) / 2) ^ ℓ * P j t ∂ν := by
        have hcont_f : Continuous (fun t : ℝ => ((1 + t) / 2) ^ ℓ * P j t) :=
          (((continuous_const.add continuous_id).div_const 2).pow ℓ).mul (hP_cont j)
        rw [← hlaw, integral_map continuous_sphereDot.measurable.aemeasurable hcont_f.aestronglyMeasurable]
        have hrew : (fun p : Sphere n × Sphere n => ((1 + sphereDot p.1 p.2) / 2) ^ ℓ * P j (sphereDot p.1 p.2)) =
            fun p => ∑ σ : Fin ℓ → Option (Fin n), Φ σ p.1 * Φ σ p.2 * P j (sphereDot p.1 p.2) := by
          ext p; rw [hpow p.1 p.2, Finset.sum_mul]
        rw [hrew, integral_finsetSum Finset.univ]
        · exact Finset.sum_nonneg fun σ _ =>
            h_psd_bilinear_nn (Φ σ) (hΦ_cont σ) (fun p => P j (sphereDot p.1 p.2))
              ((hP_cont j).comp continuous_sphereDot) (hP_psd j)
        · intro σ _
          have hc : Continuous (fun p : Sphere n × Sphere n => Φ σ p.1 * Φ σ p.2 * P j (sphereDot p.1 p.2)) :=
            (((hΦ_cont σ).comp continuous_fst).mul ((hΦ_cont σ).comp continuous_snd)).mul
              ((hP_cont j).comp continuous_sphereDot)
          obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
          exact Integrable.of_bound hc.aestronglyMeasurable B
            (Filter.Eventually.of_forall fun p => hB p (Set.mem_univ p))
      rw [hcoeff_eq] at h_int_nn
      exact nonneg_of_mul_nonneg_left h_int_nn (hP_sq_pos j)
    · rw [hb_supp j (by omega)]
  -- Step 2: Choose ℓ large enough that ∫ ((1+t)/2)^ℓ dν > 2 ((1+s)/2)^ℓ.
  set t₀ : ℝ := (s + 1) / 2
  have ht₀_gt : s < t₀ := by dsimp [t₀]; linarith
  have ht₀_lt : t₀ < 1 := by dsimp [t₀]; linarith
  have hcap_pos : 0 < (ν (Set.Icc t₀ 1)).toReal := hν_cap t₀ 1 (by linarith) ht₀_lt (le_refl 1)
  have hratio : 1 < ((1 + t₀) / 2) / ((1 + s) / 2) := by
    rw [one_lt_div (by linarith : (0 : ℝ) < (1 + s) / 2)]
    linarith
  obtain ⟨ℓ, hℓ⟩ := pow_unbounded_of_one_lt (2 / (ν (Set.Icc t₀ 1)).toReal) hratio
  obtain ⟨d, b, hb_nn, hb_supp, hb_eq⟩ := hpow_exp ℓ
  -- Compute b 0 = ∫ ((1+t)/2)^ℓ dν.
  have hb0_eq : b 0 = ∫ t, ((1 + t) / 2) ^ ℓ ∂ν := by
    simp_rw [hb_eq]
    rw [integral_finsetSum (Finset.range (d + 1)) (fun j _ => (hP_int j).const_mul (b j))]
    rw [Finset.sum_eq_single 0]
    · simp [hP0]
    · intro j _ hj0
      rw [integral_const_mul, hP_orth0 j (Nat.pos_of_ne_zero hj0), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h
  -- Lower bound b 0 using the cap [t₀, 1].
  have hmean_gt : 2 * ((1 + s) / 2) ^ ℓ < b 0 := by
    rw [hb0_eq]
    have hpow_int : Integrable (fun t => ((1 + t) / 2) ^ ℓ) ν := by
      simp_rw [hb_eq]
      exact integrable_finset_sum _ fun j _ => (hP_int j).const_mul (b j)
    have hcap_le : (ν (Set.Icc t₀ 1)).toReal * ((1 + t₀) / 2) ^ ℓ ≤
        ∫ t, ((1 + t) / 2) ^ ℓ ∂ν := by
      have h1 : (ν (Set.Icc t₀ 1)).toReal * ((1 + t₀) / 2) ^ ℓ =
          ∫ _ in Set.Icc t₀ 1, ((1 + t₀) / 2) ^ ℓ ∂ν := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
      rw [h1]
      have h2 : ∫ _ in Set.Icc t₀ 1, ((1 + t₀) / 2) ^ ℓ ∂ν ≤
          ∫ t in Set.Icc t₀ 1, ((1 + t) / 2) ^ ℓ ∂ν := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν _)) hpow_int.integrableOn
          measurableSet_Icc fun t ht => ?_
        exact pow_le_pow_left₀ (by linarith) (by linarith [ht.1]) ℓ
      have h3 : ∫ t in Set.Icc t₀ 1, ((1 + t) / 2) ^ ℓ ∂ν ≤ ∫ t, ((1 + t) / 2) ^ ℓ ∂ν := by
        refine setIntegral_le_integral hpow_int ?_
        filter_upwards [ae_iff.mpr hν_supp] with t ht
        exact pow_nonneg (by linarith [ht.1]) ℓ
      exact h2.trans h3
    have hpos_s : 0 < ((1 + s) / 2) ^ ℓ := pow_pos (by linarith) ℓ
    have hmul : 2 * ((1 + s) / 2) ^ ℓ < (ν (Set.Icc t₀ 1)).toReal * ((1 + t₀) / 2) ^ ℓ := by
      rw [div_pow] at hℓ
      have h1 := (div_lt_div_iff₀ hcap_pos hpos_s).mp hℓ
      linarith
    linarith
  -- Step 3: Subtract 2((1+s)/2)^ℓ from b 0 and normalize by Z = b 0 - 2((1+s)/2)^ℓ > 0.
  set Z : ℝ := b 0 - 2 * ((1 + s) / 2) ^ ℓ
  have hZ_pos : 0 < Z := sub_pos.mpr hmean_gt
  let c : ℕ → ℝ := fun j => if j = 0 then 1 else b j / Z
  refine ⟨d, c, ((1 + s) / 2) ^ ℓ / Z, div_pos (pow_pos (by linarith) ℓ) hZ_pos,
    by simp [c], ?_, ?_, ?_⟩
  · intro j; by_cases hj : j = 0 <;> simp [c, hj]; exact div_nonneg (hb_nn j) hZ_pos.le
  · intro j hj; simp [c, show j ≠ 0 by omega, hb_supp j hj]
  · intro t ht
    have hsum : ∑ j ∈ Finset.range (d + 1), c j * P j t =
        (((1 + t) / 2) ^ ℓ - 2 * ((1 + s) / 2) ^ ℓ) / Z := by
      rw [hb_eq t, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [c, ↓reduceIte, hP0 t, mul_one]
      have htail : ∑ x ∈ Finset.range d, (if x + 1 = 0 then 1 else b (x + 1) / Z) * P (x + 1) t =
          (∑ x ∈ Finset.range d, b (x + 1) * P (x + 1) t) / Z := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by simp [div_mul_eq_mul_div]
      rw [htail]
      field_simp [hZ_pos.ne']
      simp only [Z]; ring
    rw [hsum, ← neg_div, div_le_div_iff_of_pos_right hZ_pos]
    have hpow_le : ((1 + t) / 2) ^ ℓ ≤ ((1 + s) / 2) ^ ℓ :=
      pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) ℓ
    linarith

/-- **Polynomials suffice for the spherical Delsarte infimum (Section 4, lines 282–287).**
Mixing arbitrarily little of a strictly feasible polynomial into any feasible Delsarte series
and truncating shows `delsartePolyVal s P = delsarteVal s P`. -/
theorem delsartePolyVal_eq_delsarteVal {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (hν_supp : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hν_cap : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → 0 < (ν (Set.Icc a b)).toReal)
    {P : ℕ → ℝ → ℝ}
    (hP_cont : ∀ j, Continuous (P j))
    (hP0 : ∀ t, P 0 t = 1)
    (hP_one : ∀ j, P j 1 = 1)
    (hP_bd : ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P j t| ≤ 1)
    (hP_int : ∀ j, Integrable (P j) ν)
    (hP_orth : ∀ j k, j ≠ k → ∫ t, P j t * P k t ∂ν = 0)
    (hP_span : ∀ q : Polynomial ℝ, ∃ (d : ℕ) (b : ℕ → ℝ), (∀ j > d, b j = 0) ∧
      ∀ t, q.eval t = ∑ j ∈ Finset.range (d + 1), b j * P j t)
    (hP_psd : ∀ j, IsPSDKernel (fun p : Sphere n × Sphere n => P j (sphereDot p.1 p.2))) :
    delsartePolyVal s P = delsarteVal s P := by
  obtain ⟨d₀, c₀, η, hη, hc0, hc_nn, hc_supp, hc_strict⟩ :=
    exists_strict_delsarte_poly hs0 hs1 μ hlaw hν_supp hν_cap hP_cont hP0 hP_one hP_int hP_orth
      hP_span hP_psd
  have hpoly_nonempty : { v : ℝ | ∃ d a, IsDelsartePoly s P d a ∧ v = ∑ j ∈ Finset.range (d + 1), a j }.Nonempty := by
    refine ⟨∑ j ∈ Finset.range (d₀ + 1), c₀ j, d₀, c₀, ⟨hc0, hc_nn, hc_supp, fun t ht =>
      (hc_strict t ht).trans (by linarith)⟩, rfl⟩
  have hser_bdd : BddBelow { v : ℝ | ∃ a, IsDelsarteSeries s P a ∧ v = ∑' j, a j } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact tsum_nonneg ha.2.1
  have hpoly_sub : { v : ℝ | ∃ d a, IsDelsartePoly s P d a ∧ v = ∑ j ∈ Finset.range (d + 1), a j } ⊆
      { v : ℝ | ∃ a, IsDelsarteSeries s P a ∧ v = ∑' j, a j } := by
    rintro _ ⟨d, a, ⟨ha0, ha_nn, ha_supp, ha_le⟩, rfl⟩
    refine ⟨a, ⟨ha0, ha_nn, ?_, fun t ht => ?_⟩, ?_⟩
    · exact summable_of_ne_finset_zero (s := Finset.range (d + 1)) fun j hj =>
        ha_supp j (by simp only [Finset.mem_range, not_lt] at hj; omega)
    · rw [tsum_eq_sum (s := Finset.range (d + 1)) fun j hj => by
        simp only [Finset.mem_range, not_lt] at hj; rw [ha_supp j (by omega), zero_mul]]
      exact ha_le t ht
    · exact (tsum_eq_sum (s := Finset.range (d + 1)) fun j hj => by
        simp only [Finset.mem_range, not_lt] at hj; exact ha_supp j (by omega)).symm
  apply le_antisymm
  · -- Show delsartePolyVal ≤ delsarteVal by mixing + truncation.
    refine le_csInf (hpoly_nonempty.mono hpoly_sub) ?_
    rintro _ ⟨a, ⟨ha0, ha_nn, ha_sum, ha_le⟩, rfl⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    set C₀ : ℝ := ∑ j ∈ Finset.range (d₀ + 1), c₀ j
    have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun j _ => hc_nn j
    set θ : ℝ := min (1 / 2) (ε / (C₀ + 1))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    -- Choose truncation degree N ≥ d₀ so that ∑_{j > N} a j ≤ θ * η.
    have h_tail_tend : Tendsto (fun N => ∑ j ∈ Finset.range (N + 1), a j) atTop (𝓝 (∑' j, a j)) :=
      (ha_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have h_ev : ∀ᶠ N in atTop, (∑' j, a j) - (∑ j ∈ Finset.range (N + 1), a j) < θ * η := by
      have h1 : Tendsto (fun N => (∑' j, a j) - (∑ j ∈ Finset.range (N + 1), a j)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := ∑' j, a j)).sub h_tail_tend
      exact h1.eventually (gt_mem_nhds (mul_pos hθ_pos hη))
    obtain ⟨N, hNd₀, hN_tail⟩ := (eventually_ge_atTop d₀ |>.and h_ev).exists
    let b : ℕ → ℝ := fun j => if j ≤ N then (1 - θ) * a j + θ * c₀ j else 0
    have hb_poly : IsDelsartePoly s P N b := by
      refine ⟨by simp [b, ha0, hc0], fun j => ?_, fun j hj => by simp [b, not_le.mpr hj], fun t ht => ?_⟩
      · by_cases hj : j ≤ N
        · simp only [b, hj, ↓reduceIte]
          exact add_nonneg (mul_nonneg (by linarith) (ha_nn j)) (mul_nonneg hθ_pos.le (hc_nn j))
        · simp [b, hj]
      · have hsum_b : ∑ j ∈ Finset.range (N + 1), b j * P j t =
            (1 - θ) * (∑ j ∈ Finset.range (N + 1), a j * P j t) +
            θ * (∑ j ∈ Finset.range (d₀ + 1), c₀ j * P j t) := by
          have hb_in : ∀ j ∈ Finset.range (N + 1), b j * P j t =
              (1 - θ) * (a j * P j t) + θ * (c₀ j * P j t) := fun j hj => by
            have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [b, hjN, ↓reduceIte]; ring
          rw [Finset.sum_congr rfl hb_in, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 2
          exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNd₀)) fun j _ hj => by
            rw [Finset.mem_range, not_lt] at hj
            rw [hc_supp j (by omega), zero_mul]).symm
        rw [hsum_b]
        -- Bound the truncation error of ∑_{j > N} a j * P j t by θ * η.
        have haP_sum : Summable (fun j => a j * P j t) := by
          refine Summable.of_norm_bounded (g := a) ha_sum fun j => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn j)]
          exact mul_le_of_le_one_right (ha_nn j) (hP_bd j t ⟨ht.1, ht.2.trans hs1.le⟩)
        have htrunc : |(∑' j, a j * P j t) - (∑ j ∈ Finset.range (N + 1), a j * P j t)| ≤ θ * η := by
          rw [← haP_sum.sum_add_tsum_nat_add (N + 1)]
          have hsub : (∑ j ∈ Finset.range (N + 1), a j * P j t) +
              (∑' j, a (j + (N + 1)) * P (j + (N + 1)) t) -
              (∑ j ∈ Finset.range (N + 1), a j * P j t) =
              ∑' j, a (j + (N + 1)) * P (j + (N + 1)) t := by ring
          rw [hsub]
          have htail_eq : ∑' j, a (j + (N + 1)) =
              (∑' j, a j) - (∑ j ∈ Finset.range (N + 1), a j) := by
            have h := ha_sum.sum_add_tsum_nat_add (N + 1)
            linarith
          have habs_le : |∑' j, a (j + (N + 1)) * P (j + (N + 1)) t| ≤ ∑' j, a (j + (N + 1)) := by
            calc |∑' j, a (j + (N + 1)) * P (j + (N + 1)) t|
                = ‖∑' j, a (j + (N + 1)) * P (j + (N + 1)) t‖ := (Real.norm_eq_abs _).symm
              _ ≤ ∑' j, ‖a (j + (N + 1)) * P (j + (N + 1)) t‖ :=
                  norm_tsum_le_tsum_norm ((haP_sum.comp_injective (add_left_injective (N + 1))).norm)
              _ ≤ ∑' j, a (j + (N + 1)) := by
                  refine Summable.tsum_le_tsum (fun j => ?_)
                    ((haP_sum.comp_injective (add_left_injective (N + 1))).norm)
                    (ha_sum.comp_injective (add_left_injective (N + 1)))
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn _)]
                  exact mul_le_of_le_one_right (ha_nn _) (hP_bd _ t ⟨ht.1, ht.2.trans hs1.le⟩)
          linarith
        have h1 : ∑ j ∈ Finset.range (N + 1), a j * P j t ≤ θ * η := by
          linarith [ha_le t ht, (abs_le.mp htrunc).1]
        have h2 : ∑ j ∈ Finset.range (d₀ + 1), c₀ j * P j t ≤ -η := hc_strict t ht
        nlinarith [mul_nonneg (sq_nonneg θ) hη.le,
          mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - θ),
          mul_le_mul_of_nonneg_left h2 hθ_pos.le]
    have hval_le : delsartePolyVal s P ≤ ∑ j ∈ Finset.range (N + 1), b j :=
      csInf_le (hser_bdd.mono hpoly_sub) ⟨N, b, hb_poly, rfl⟩
    have hsum_b_le : ∑ j ∈ Finset.range (N + 1), b j ≤ (∑' j, a j) + ε := by
      have h1 : ∑ j ∈ Finset.range (N + 1), b j =
          (1 - θ) * (∑ j ∈ Finset.range (N + 1), a j) + θ * C₀ := by
        have hb_in : ∀ j ∈ Finset.range (N + 1), b j = (1 - θ) * a j + θ * c₀ j := fun j hj => by
          simp [b, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
        rw [Finset.sum_congr rfl hb_in, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNd₀)) fun j _ hj => by
          rw [Finset.mem_range, not_lt] at hj; exact hc_supp j (by omega)).symm
      rw [h1]
      have hfin_le : ∑ j ∈ Finset.range (N + 1), a j ≤ ∑' j, a j :=
        ha_sum.sum_le_tsum _ fun j _ => ha_nn j
      have hθC : θ * C₀ ≤ ε := by
        have hle : θ ≤ ε / (C₀ + 1) := min_le_right _ _
        have hC1 : 0 < C₀ + 1 := by positivity
        calc θ * C₀ ≤ (ε / (C₀ + 1)) * C₀ := mul_le_mul_of_nonneg_right hle hC₀_nn
          _ ≤ (ε / (C₀ + 1)) * (C₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε := by field_simp [hC1.ne']
      have htsum_nn : 0 ≤ ∑' j, a j := tsum_nonneg ha_nn
      nlinarith
    linarith
  · exact csInf_le_csInf hser_bdd hpoly_nonempty hpoly_sub

/-! ### Part 4: Concrete spherical pair density `ω_n` and normalized Gegenbauer polynomials `P_k^n` -/

/-- Unnormalized spherical pair weight `(1 - t^2)^{(n-3)/2}` on `[-1, 1]` (Section 2). -/
noncomputable def sphericalWeight (n : ℕ) (t : ℝ) : ℝ :=
  (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)

/-- Concrete normalized spherical pair density `ω_n(t) = Z_n⁻¹ (1 - t^2)^{(n-3)/2}` on `[-1, 1]`
(Section 2, line 72). -/
noncomputable def sphericalDensity (n : ℕ) (t : ℝ) : ℝ :=
  (∫ u in Set.Icc (-1 : ℝ) 1, sphericalWeight n u)⁻¹ * sphericalWeight n t

lemma sphericalWeight_nonneg {n : ℕ} (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ sphericalWeight n t := by
  unfold sphericalWeight
  exact Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _

lemma sphericalWeight_le_one {n : ℕ} (hn : 3 ≤ n) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    sphericalWeight n t ≤ 1 := by
  unfold sphericalWeight
  have hexp : 0 ≤ ((n : ℝ) - 3) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h2 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
  exact Real.rpow_le_one h1 h2 hexp

lemma measurable_sphericalWeight (n : ℕ) : Measurable (sphericalWeight n) := by
  unfold sphericalWeight
  exact (measurable_const.sub (measurable_id.pow_const 2)).pow_const _

lemma integrableOn_sphericalWeight {n : ℕ} (hn : 3 ≤ n) :
    IntegrableOn (sphericalWeight n) (Set.Icc (-1 : ℝ) 1) volume := by
  refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (measurable_sphericalWeight n).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sphericalWeight_nonneg t ht)]
  exact sphericalWeight_le_one hn t ht

lemma integral_sphericalWeight_Icc_pos {n : ℕ} (hn : 3 ≤ n) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < ∫ t in Set.Icc a b, sphericalWeight n t := by
  set m : ℝ := (a + b) / 2
  set r : ℝ := (b - a) / 4
  have hr : 0 < r := by dsimp [r]; linarith
  set a' : ℝ := m - r
  set b' : ℝ := m + r
  have hsub : Set.Icc a' b' ⊆ Set.Icc a b := fun t ht =>
    ⟨by dsimp [a', m, r] at ht; linarith [ht.1], by dsimp [b', m, r] at ht; linarith [ht.2]⟩
  have hsub1 : Set.Icc a b ⊆ Set.Icc (-1 : ℝ) 1 := fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have ha'_gt : -1 < a' := by dsimp [a', m, r]; linarith
  have hb'_lt : b' < 1 := by dsimp [b', m, r]; linarith
  set c0 : ℝ := min (1 - a' ^ 2) (1 - b' ^ 2)
  have hc0_pos : 0 < c0 := lt_min (by nlinarith) (by nlinarith)
  have hhexp : 0 ≤ ((n : ℝ) - 3) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlow : ∀ t ∈ Set.Icc a' b', c0 ^ (((n : ℝ) - 3) / 2) ≤ sphericalWeight n t := fun t ht => by
    unfold sphericalWeight
    have ht_sq : t ^ 2 ≤ max (a' ^ 2) (b' ^ 2) := by
      rcases le_total 0 t with ht0 | ht0
      · exact (sq_le_sq.mpr (by rw [abs_of_nonneg ht0]; exact ht.2.trans (le_abs_self _))).trans
          (le_max_right _ _)
      · exact (sq_le_sq.mpr (by rw [abs_of_nonpos ht0]; linarith [ht.1, neg_le_abs a'])).trans
          (le_max_left _ _)
    have h1mt : c0 ≤ 1 - t ^ 2 := by
      have : c0 = 1 - max (a' ^ 2) (b' ^ 2) := by
        dsimp [c0]
        rcases le_total (a' ^ 2) (b' ^ 2) with h | h
        · rw [max_eq_right h, min_eq_right (by linarith)]
        · rw [max_eq_left h, min_eq_left (by linarith)]
      linarith
    exact Real.rpow_le_rpow hc0_pos.le h1mt hhexp
  have hint_ab : IntegrableOn (sphericalWeight n) (Set.Icc a b) volume :=
    (integrableOn_sphericalWeight hn).mono_set hsub1
  have h1 : (b' - a') * c0 ^ (((n : ℝ) - 3) / 2) ≤ ∫ t in Set.Icc a' b', sphericalWeight n t := by
    have hconst : (b' - a') * c0 ^ (((n : ℝ) - 3) / 2) =
        ∫ _ in Set.Icc a' b', c0 ^ (((n : ℝ) - 3) / 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by dsimp [a', b']; linarith)]
    rw [hconst]
    exact setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      (hint_ab.mono_set hsub) measurableSet_Icc hlow
  have h2 : ∫ t in Set.Icc a' b', sphericalWeight n t ≤ ∫ t in Set.Icc a b, sphericalWeight n t :=
    setIntegral_mono_set hint_ab
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact sphericalWeight_nonneg t (hsub1 ht))
      (Filter.Eventually.of_forall fun _ ht => hsub ht)
  have hpos : 0 < (b' - a') * c0 ^ (((n : ℝ) - 3) / 2) :=
    mul_pos (by dsimp [a', b']; linarith) (Real.rpow_pos_of_pos hc0_pos _)
  linarith

lemma sphericalDensity_nonneg {n : ℕ} (hn : 3 ≤ n) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ sphericalDensity n t :=
  mul_nonneg (inv_nonneg.mpr (integral_sphericalWeight_Icc_pos hn (le_refl _) (by norm_num) (le_refl _)).le)
    (sphericalWeight_nonneg t ht)

lemma sphericalDensity_measurable (n : ℕ) : Measurable (sphericalDensity n) :=
  measurable_const.mul (measurable_sphericalWeight n)

lemma sphericalDensity_bdd {n : ℕ} (hn : 3 ≤ n) :
    ∃ Cω, ∀ t ∈ Set.Icc (-1 : ℝ) 1, sphericalDensity n t ≤ Cω := by
  refine ⟨(∫ u in Set.Icc (-1 : ℝ) 1, sphericalWeight n u)⁻¹, fun t ht => ?_⟩
  have hZ : 0 < ∫ u in Set.Icc (-1 : ℝ) 1, sphericalWeight n u :=
    integral_sphericalWeight_Icc_pos hn (le_refl _) (by norm_num) (le_refl _)
  calc sphericalDensity n t
      = (∫ u in Set.Icc (-1 : ℝ) 1, sphericalWeight n u)⁻¹ * sphericalWeight n t := rfl
    _ ≤ (∫ u in Set.Icc (-1 : ℝ) 1, sphericalWeight n u)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (sphericalWeight_le_one hn t ht) (inv_nonneg.mpr hZ.le)
    _ = (∫ u in Set.Icc (-1 : ℝ) 1, sphericalWeight n u)⁻¹ := mul_one _

lemma sphericalDensity_isProb {n : ℕ} (hn : 3 ≤ n) :
    IsProbabilityMeasure (sphericalPairMeasure (sphericalDensity n)) := by
  constructor
  rw [sphericalPairMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZ : 0 < ∫ u in Set.Icc (-1 : ℝ) 1, sphericalWeight n u :=
    integral_sphericalWeight_Icc_pos hn (le_refl _) (by norm_num) (le_refl _)
  have hint : Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1) (sphericalDensity n)) volume :=
    IntegrableOn.integrable_indicator ((integrableOn_sphericalWeight hn).const_mul _) measurableSet_Icc
  have hnn : 0 ≤ᵐ[volume] Set.indicator (Set.Icc (-1 : ℝ) 1) (sphericalDensity n) :=
    Filter.Eventually.of_forall fun t => by
      by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
      · simp [Set.indicator_of_mem ht, sphericalDensity_nonneg hn t ht]
      · simp [Set.indicator_of_notMem ht]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_indicator measurableSet_Icc]
  have heq : ∫ t in Set.Icc (-1 : ℝ) 1, sphericalDensity n t = 1 := by
    unfold sphericalDensity
    rw [integral_const_mul, inv_mul_cancel₀ hZ.ne']
  rw [heq, ENNReal.ofReal_one]

lemma sphericalDensity_cap_pos {n : ℕ} (hn : 3 ≤ n) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < (sphericalPairMeasure (sphericalDensity n) (Set.Icc a b)).toReal := by
  have hZ : 0 < ∫ u in Set.Icc (-1 : ℝ) 1, sphericalWeight n u :=
    integral_sphericalWeight_Icc_pos hn (le_refl _) (by norm_num) (le_refl _)
  have hsub : Set.Icc a b ⊆ Set.Icc (-1 : ℝ) 1 := fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hint : IntegrableOn (sphericalDensity n) (Set.Icc a b) volume :=
    IntegrableOn.mono_set ((integrableOn_sphericalWeight hn).const_mul _) hsub
  have hnn : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), 0 ≤ sphericalDensity n t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact sphericalDensity_nonneg hn t (hsub ht)
  rw [sphericalPairMeasure, withDensity_apply _ measurableSet_Icc]
  have hcongr : ∫⁻ t in Set.Icc a b,
      ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1) (sphericalDensity n) t) =
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal (sphericalDensity n t) :=
    setLIntegral_congr_fun measurableSet_Icc fun t ht => by
      rw [Set.indicator_of_mem (hsub ht)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hpos : 0 < ∫ t in Set.Icc a b, sphericalDensity n t := by
    unfold sphericalDensity
    rw [integral_const_mul]
    exact mul_pos (inv_pos.mpr hZ) (integral_sphericalWeight_Icc_pos hn ha hab hb)
  rw [ENNReal.toReal_ofReal hpos.le]
  exact hpos

/-- Concrete normalized Gegenbauer polynomials `P_k^n` (for all dimensions `n ≥ 2`, matching
Chebyshev `T_k` at `n = 2` and `C_k^{n/2-1}(t) / C_k^{n/2-1}(1)` for `n ≥ 3`;
Bachoc–Vallentin `arXiv:math/0608426v4` §2, Salmon `arXiv:2610.21263v1` §2). -/
noncomputable def gegenbauerPoly (n : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 =>
    Polynomial.C ((2 * (k : ℝ) + (n : ℝ)) / ((k : ℝ) + (n : ℝ) - 1)) * Polynomial.X *
      gegenbauerPoly n (k + 1) -
    Polynomial.C (((k : ℝ) + 1) / ((k : ℝ) + (n : ℝ) - 1)) * gegenbauerPoly n k

/-- Evaluation of the concrete normalized Gegenbauer polynomial `P_k^n(t)`. -/
noncomputable def gegenbauerEval (n k : ℕ) (t : ℝ) : ℝ :=
  (gegenbauerPoly n k).eval t

lemma gegenbauerPoly_zero (n : ℕ) : gegenbauerPoly n 0 = 1 := rfl
lemma gegenbauerPoly_one (n : ℕ) : gegenbauerPoly n 1 = Polynomial.X := rfl

lemma gegenbauerEval_zero (n : ℕ) (t : ℝ) : gegenbauerEval n 0 t = 1 := by
  simp [gegenbauerEval, gegenbauerPoly]

lemma gegenbauerEval_one (n : ℕ) (t : ℝ) : gegenbauerEval n 1 t = t := by
  simp [gegenbauerEval, gegenbauerPoly]

lemma gegenbauerPoly_eval_one {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, (gegenbauerPoly n k).eval 1 = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [gegenbauerPoly]
    | 1 => simp [gegenbauerPoly]
    | m + 2 =>
      simp only [gegenbauerPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, ih (m + 1) (by omega), ih m (by omega), mul_one]
      have hden : (m : ℝ) + (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Nat.cast_nonneg (α := ℝ) m]
      field_simp [hden]
      ring

lemma gegenbauerEval_at_one {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : gegenbauerEval n k 1 = 1 :=
  gegenbauerPoly_eval_one hn k

lemma gegenbauerPoly_coeff_zero_of_gt_or_parity (n : ℕ) :
    ∀ k m : ℕ, (k < m ∨ m % 2 ≠ k % 2) → (gegenbauerPoly n k).coeff m = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m hm
    match k with
    | 0 =>
      simp only [gegenbauerPoly, Polynomial.coeff_one]
      rcases hm with hlt | hpar
      · exact if_neg (by omega)
      · exact if_neg (by intro h0; subst h0; simp at hpar)
    | 1 =>
      simp only [gegenbauerPoly, Polynomial.coeff_X]
      rcases hm with hlt | hpar
      · exact if_neg (by omega)
      · exact if_neg (by intro h1; subst h1; simp at hpar)
    | k' + 2 =>
      simp only [gegenbauerPoly, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
      have h1 : (gegenbauerPoly n k').coeff m = 0 := by
        apply ih k' (by omega) m
        rcases hm with hlt | hpar
        · left; omega
        · right; omega
      have h2 : (Polynomial.X * gegenbauerPoly n (k' + 1)).coeff m = 0 := by
        cases m with
        | zero => simp
        | succ m' =>
          rw [Polynomial.coeff_X_mul]
          apply ih (k' + 1) (by omega) m'
          rcases hm with hlt | hpar
          · left; omega
          · right; omega
      rw [h1, h2]; ring

lemma gegenbauerPoly_natDegree_and_lead {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, (gegenbauerPoly n k).natDegree = k ∧ 0 < (gegenbauerPoly n k).coeff k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [gegenbauerPoly]
    | 1 => simp [gegenbauerPoly]
    | m + 2 =>
      have hprev := ih (m + 1) (by omega)
      have hden_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hnum_pos : (0 : ℝ) < 2 * (m : ℝ) + (n : ℝ) := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hcoeff : (gegenbauerPoly n (m + 2)).coeff (m + 2) =
          ((2 * (m : ℝ) + (n : ℝ)) / ((m : ℝ) + (n : ℝ) - 1)) *
            (gegenbauerPoly n (m + 1)).coeff (m + 1) := by
        simp only [gegenbauerPoly, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
        have hx : (Polynomial.X * gegenbauerPoly n (m + 1)).coeff (m + 2) =
            (gegenbauerPoly n (m + 1)).coeff (m + 1) := by
          rw [Polynomial.coeff_X_mul]
        have hzero : (gegenbauerPoly n m).coeff (m + 2) = 0 :=
          gegenbauerPoly_coeff_zero_of_gt_or_parity n m (m + 2) (Or.inl (by omega))
        rw [hx, hzero, mul_zero, sub_zero]
      have hpos : 0 < (gegenbauerPoly n (m + 2)).coeff (m + 2) := by
        rw [hcoeff]
        exact mul_pos (div_pos hnum_pos hden_pos) hprev.2
      have hle : (gegenbauerPoly n (m + 2)).natDegree ≤ m + 2 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        exact gegenbauerPoly_coeff_zero_of_gt_or_parity n (m + 2) j (Or.inl hj)
      have hge : m + 2 ≤ (gegenbauerPoly n (m + 2)).natDegree :=
        Polynomial.le_natDegree_of_ne_zero hpos.ne'
      exact ⟨le_antisymm hle hge, hpos⟩

lemma gegenbauerPoly_span {n : ℕ} (hn : 2 ≤ n) (q : Polynomial ℝ) :
    ∃ (d : ℕ) (b : ℕ → ℝ), (∀ j > d, b j = 0) ∧
      ∀ t, q.eval t = ∑ j ∈ Finset.range (d + 1), b j * gegenbauerEval n j t := by
  suffices h : ∀ N : ℕ, ∀ p : Polynomial ℝ, p.natDegree ≤ N →
      ∃ b : ℕ → ℝ, (∀ j > N, b j = 0) ∧
        p = ∑ j ∈ Finset.range (N + 1), Polynomial.C (b j) * gegenbauerPoly n j by
    obtain ⟨b, hb_supp, hpeq⟩ := h q.natDegree q (le_refl _)
    refine ⟨q.natDegree, b, hb_supp, fun t => ?_⟩
    conv_lhs => rw [hpeq]
    simp [gegenbauerEval, Polynomial.eval_finsetSum]
  intro N
  induction N with
  | zero =>
    intro p hp
    have hdeg0 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    refine ⟨fun j => if j = 0 then p.coeff 0 else 0, fun j hj => by simp [show j ≠ 0 by omega], ?_⟩
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, ↓reduceIte, gegenbauerPoly,
      mul_one]
    exact hdeg0
  | succ N ih =>
    intro p hp
    have hlead := (gegenbauerPoly_natDegree_and_lead hn (N + 1)).2
    have hdegP := (gegenbauerPoly_natDegree_and_lead hn (N + 1)).1
    set c : ℝ := p.coeff (N + 1) / (gegenbauerPoly n (N + 1)).coeff (N + 1)
    set r : Polynomial ℝ := p - Polynomial.C c * gegenbauerPoly n (N + 1)
    have hr_deg : r.natDegree ≤ N := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hj1 : j = N + 1
      · subst hj1
        dsimp only [c]
        rw [div_mul_cancel₀ _ hlead.ne', sub_self]
      · have hjgt : N + 1 < j := by omega
        have hp0 : p.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hjgt)
        have hP0 : (gegenbauerPoly n (N + 1)).coeff j = 0 :=
          gegenbauerPoly_coeff_zero_of_gt_or_parity n (N + 1) j (Or.inl hjgt)
        rw [hp0, hP0, mul_zero, sub_zero]
    obtain ⟨b₀, hb₀_supp, hreq⟩ := ih r hr_deg
    refine ⟨fun j => if j = N + 1 then c else b₀ j, fun j hj => by
      simp [show j ≠ N + 1 by omega, hb₀_supp j (by omega)], ?_⟩
    rw [Finset.sum_range_succ]
    have hprev : ∑ j ∈ Finset.range (N + 1),
        Polynomial.C (if j = N + 1 then c else b₀ j) * gegenbauerPoly n j = r := by
      rw [hreq]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp [show j ≠ N + 1 by omega]
    rw [hprev]
    simp only [↓reduceIte, r]
    ring

/-! ### Part 5: Concrete paper statements for `lem:tail` and `lem:density` -/

/-- **Lemma 2 (`lem:tail`, Signed concentration bound).**
Instantiates `signed_concentration_general` with the concrete spherical pair density
`sphericalDensity` and normalized Gegenbauer polynomials `gegenbauerEval`, discharging
nonnegativity, measurability, boundedness, probability normalization, and polynomiality
directly from the lemmas proved above in `KernelTools.lean`. -/
theorem signed_concentration
    (s u R : ℝ) (hus : 0 < u ∧ u < s ∧ s < 1)
    (hP_bd : ∀ n : ℕ, 3 ≤ n → ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |gegenbauerEval n j t| ≤ 1)
    (h_salmon_3_9 : SalmonLemma3_9 sphericalDensity gegenbauerEval R)
    (h_salmon_4_8 : SalmonTheorem4_8 sphericalDensity gegenbauerEval u R) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (S : Finset ℕ) (a : ℕ → ℝ),
        let g : ℝ → ℝ := fun t => ∑ j ∈ S, a j * gegenbauerEval n j t
        let A : ℝ := ∑ j ∈ S, |a j|
        let M : ℝ := ∫ t, |g t| ∂(sphericalPairMeasure (sphericalDensity n))
        A ≤ Real.exp ((n : ℝ) * R) * M →
        ∫ t in Set.Ioi s, |g t| ∂(sphericalPairMeasure (sphericalDensity n)) ≤
          Real.exp (-γ * (n : ℝ)) * M :=
  signed_concentration_general s u R hus.2.1 sphericalDensity gegenbauerEval
    (fun _ hn t ht => sphericalDensity_nonneg hn t ht)
    (fun n _ => sphericalDensity_measurable n)
    (fun _ hn => sphericalDensity_bdd hn)
    (fun _ hn => sphericalDensity_isProb hn)
    (fun n _ j => ⟨gegenbauerPoly n j, fun _ => rfl⟩)
    hP_bd h_salmon_3_9 h_salmon_4_8

/-- **Lemma 3 (`lem:density`, Existence of nearly-flat pair density and spectral bound).**
Instantiates `pair_density_existence_general` for `0 < s < 1` with the concrete spherical pair
density `sphericalDensity` and normalized Gegenbauer polynomials `gegenbauerEval`, discharging
pair-measure normalization, polynomiality, `P_0 = 1`, and polynomial span directly from the
lemmas proved above in `KernelTools.lean`. -/
theorem pair_density_existence
    (s R γ : ℝ) (hs : 0 < s ∧ s < 1) (hR : 0 < R) (hγ : 0 < γ)
    (μ : ∀ n, Measure (Sphere n))
    (hμ_prob : ∀ n : ℕ, 3 ≤ n → IsProbabilityMeasure (μ n))
    (hlaw : ∀ n : ℕ, 3 ≤ n →
      ((μ n).prod (μ n)).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) =
        sphericalPairMeasure (sphericalDensity n))
    (hP_bd : ∀ n : ℕ, 3 ≤ n → ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |gegenbauerEval n j t| ≤ 1)
    (h_harmonics : SphericalHarmonicsSetup gegenbauerEval μ)
    (N_tail : ℕ)
    (h_tail : ∀ n : ℕ, N_tail ≤ n →
      ∀ (S : Finset ℕ) (a : ℕ → ℝ),
        let g : ℝ → ℝ := fun t => ∑ j ∈ S, a j * gegenbauerEval n j t
        (∑ j ∈ S, |a j|) ≤ Real.exp ((n : ℝ) * R) *
          (∫ t, |g t| ∂(sphericalPairMeasure (sphericalDensity n))) →
        ∫ t in Set.Ioi s, |g t| ∂(sphericalPairMeasure (sphericalDensity n)) ≤
          Real.exp (-γ * (n : ℝ)) *
            (∫ t, |g t| ∂(sphericalPairMeasure (sphericalDensity n)))) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      ∃ (hn3 : 3 ≤ n),
      letI := hμ_prob n hn3
      let h := Real.exp (-(n : ℝ) * R)
      let ε := 2 * Real.exp (-γ * (n : ℝ))
      let C := (1 + ε) / (1 - h)
      let ρ := h / (1 - h)
      ∃ (b : ℝ → ℝ) (hb_meas : Measurable b) (hb_bd : ∃ M, ∀ t, |b t| ≤ M),
        (∀ t, 0 ≤ b t ∧ b t ≤ C) ∧
        (∀ t > s, b t = 0) ∧
        (∫ t, b t ∂(sphericalPairMeasure (sphericalDensity n)) = 1) ∧
        (∀ j ≥ 1, |∫ t, b t * gegenbauerEval n j t ∂(sphericalPairMeasure (sphericalDensity n))| ≤ ρ) ∧
        ‖kernelOp (μ n) (hlaw n hn3) b hb_meas hb_bd - constProj (μ n) (hlaw n hn3)‖ ≤ ρ := by
  let _ := hs
  exact pair_density_existence_general s R γ hR hγ sphericalDensity gegenbauerEval μ
    (fun _ hn => sphericalDensity_isProb hn)
    hμ_prob hlaw
    (fun n _ j => ⟨gegenbauerPoly n j, fun _ => rfl⟩)
    (fun n _ t => gegenbauerEval_zero n t)
    hP_bd
    (fun n hn q => by
      obtain ⟨d, b, _, hb⟩ := gegenbauerPoly_span (n := n) (by omega) q
      exact ⟨Finset.range (d + 1), b, fun t _ => hb t⟩)
    h_harmonics N_tail h_tail

end KissingSDP
