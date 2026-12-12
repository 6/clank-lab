import CyclicResultants.Base
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Lagrange

noncomputable section

open Polynomial
open scoped BigOperators

namespace SZ

variable {K : Type} [Field K] {g : ℕ}

/-- The trace polynomial of index `n` evaluates at `z + z⁻¹` to `z ^ n + (z⁻¹) ^ n`. -/
private def chartTrace (K : Type) [Field K] : ℕ → K[X]
  | 0 => 2
  | 1 => X
  | n + 2 => X * chartTrace K (n + 1) - chartTrace K n

private lemma chartTrace_monic (K : Type) [Field K] :
    ∀ n : ℕ, 0 < n → IsMonicOfDegree (chartTrace K n) n
  | 1, _ => isMonicOfDegree_X K
  | n + 2, _ => by
    have h := (isMonicOfDegree_X K).mul (chartTrace_monic K (n + 1) (by omega))
    rw [show 1 + (n + 1) = n + 2 by omega] at h
    apply h.sub
    cases n with
    | zero => simp [chartTrace]
    | succ n =>
      rw [(chartTrace_monic K (n + 1) (by omega)).natDegree_eq]
      omega

private lemma chartTrace_eval {z : K} (hz : z ≠ 0) :
    ∀ n : ℕ, (chartTrace K n).eval (z + z⁻¹) = z ^ n + (z⁻¹) ^ n
  | 0 => by norm_num [chartTrace]
  | 1 => by simp [chartTrace]
  | n + 2 => by
    simp only [chartTrace, eval_sub, eval_mul, eval_X, chartTrace_eval hz (n + 1),
      chartTrace_eval hz n, pow_succ]
    linear_combination (z ^ n + z⁻¹ ^ n) * mul_inv_cancel₀ hz

/-- The basis for the lower terms uses `1` for the unpaired middle coefficient. -/
private def chartSequence (K : Type) [Field K] : Polynomial.Sequence K where
  elems' n := if n = 0 then 1 else chartTrace K n
  degree_eq' n := by
    split_ifs with hn
    · simp [hn]
    · have h := chartTrace_monic K n (Nat.pos_of_ne_zero hn)
      rw [degree_eq_natDegree h.monic.ne_zero, h.natDegree_eq]

private lemma chartSequence_natDegree (n : ℕ) :
    ((chartSequence K) n).natDegree = n := by
  have h := (chartSequence K).degree_eq n
  exact natDegree_eq_of_degree_eq_some h

private lemma chartSequence_pair {z : K} (hz : z ≠ 0) {i : ℕ} (hi : i ≤ g) :
    z ^ g * ((chartSequence K) (g - i)).eval (z + z⁻¹) =
      if i = g then z ^ g else z ^ i + z ^ (2 * g - i) := by
  by_cases h : i = g
  · simp [h, chartSequence]
  · have hgi : g - i ≠ 0 := by omega
    change z ^ g * (if g - i = 0 then 1 else chartTrace K (g - i)).eval _ = _
    rw [ite_eq_right hgi, ite_eq_right h, chartTrace_eval hz, mul_add, ← pow_add]
    have hinv : z ^ g * (z⁻¹) ^ (g - i) = z ^ i := by
      calc
        _ = (z ^ i * z ^ (g - i)) * (z⁻¹) ^ (g - i) := by
          rw [← pow_add, Nat.add_sub_of_le hi]
        _ = z ^ i := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
    rw [hinv, show g + (g - i) = 2 * g - i by omega, add_comm]

private def chartTail (c : Fin g → K) : K[X] :=
  ∑ i, c i • (chartSequence K) (g - (i.val + 1))

private def chartNormalized (c : Fin g → K) : K[X] :=
  chartTrace K g + chartTail c

private lemma chartTail_degree (hg : 0 < g) (c : Fin g → K) :
    (chartTail c).natDegree < g := by
  apply Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := g - 1) ?_) (by omega)
  intro i _
  exact (natDegree_smul_le _ _).trans (by rw [chartSequence_natDegree]; omega)

private lemma chartNormalized_monic (hg : 0 < g) (c : Fin g → K) :
    IsMonicOfDegree (chartNormalized c) g :=
  (chartTrace_monic K g hg).add_right (chartTail_degree hg c)

private lemma chart_pal_eval {f : K[X]} (hg : 0 < g) (hf : Pal g f)
    {z : K} (hz : z ≠ 0) :
    f.eval z = z ^ g * (chartNormalized (coeffs g f)).eval (z + z⁻¹) := by
  have htop : f.coeff (2 * g) = 1 := hf.2.1 ▸ hf.1.coeff_natDegree
  have hzero : f.coeff 0 = 1 := by simpa using (hf.2.2 0 (by omega)).trans htop
  have hlow : ∀ i ∈ Finset.range g, f.coeff (g + 1 + (g - 1 - i)) =
      f.coeff i ∧ g + 1 + (g - 1 - i) = 2 * g - i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have heq : g + 1 + (g - 1 - i) = 2 * g - i := by omega
    exact ⟨heq ▸ (hf.2.2 i (by omega)).symm, heq⟩
  -- Reflect the upper half of the coefficient sum and pair it with the lower half.
  have hsplit : f.eval z = ∑ i ∈ Finset.range (g + 1),
      f.coeff i * (if i = g then z ^ g else z ^ i + z ^ (2 * g - i)) := by
    rw [eval_eq_sum_range, hf.2.1, show 2 * g + 1 = (g + 1) + g by omega,
      Finset.sum_range_add, Finset.sum_range_succ (n := g)]
    rw [← Finset.sum_range_reflect (fun i => f.coeff (g + 1 + i) * z ^ (g + 1 + i)) g]
    rw [Finset.sum_range_succ, ite_eq_left rfl]
    rw [add_assoc, add_comm (f.coeff g * z ^ g), ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [(hlow i hi).1, (hlow i hi).2]
    rw [ite_eq_right (ne_of_lt (Finset.mem_range.mp hi)), mul_add]
  rw [hsplit, Finset.sum_range_succ', hzero, one_mul, ite_eq_right (by omega : 0 ≠ g)]
  simp only [chartNormalized, chartTail, eval_add, eval_finsetSum, eval_smul,
    smul_eq_mul, mul_add, Finset.mul_sum]
  have hlead : z ^ g * (chartTrace K g).eval (z + z⁻¹) = z ^ 0 + z ^ (2 * g - 0) := by
    simpa [chartSequence, Nat.ne_of_gt hg, Nat.ne_of_lt hg] using (chartSequence_pair hz (Nat.zero_le g))
  rw [hlead, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_left_comm, chartSequence_pair hz (show i.val + 1 ≤ g by omega)]
  rfl

private def chartWeight (a c : Fin g → K) (i : Fin g) : K :=
  (chartNormalized c).eval (a i) / L a i (a i)

private lemma chart_nodes_injective {S : Fin g → Finset K} {a : Fin g → K}
    (ha : Good S a) : Function.Injective a := by
  intro i j hij
  by_contra h
  exact Finset.disjoint_left.mp (ha.sep i j h) (ha.mem i) (hij ▸ ha.mem j)

private lemma chart_L_ne_zero {S : Fin g → Finset K} {a : Fin g → K}
    (ha : Good S a) (i : Fin g) : L a i (a i) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  exact div_ne_zero (sub_ne_zero.mpr ((chart_nodes_injective ha).ne hji.symm))
    (sub_ne_zero.mpr (ha.away j (a j) (ha.mem j)).symm)

private lemma chart_L_at_other {a : Fin g → K} {i j : Fin g} (h : i ≠ j) :
    L a j (a i) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
  simp

def chartLPoly (a : Fin g → K) (i : Fin g) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, C ((2 - a j)⁻¹) * (X - C (a j))

lemma chartLPoly_eval (a : Fin g → K) (i : Fin g) (x : K) :
    (chartLPoly a i).eval x = L a i x := by
  simp only [chartLPoly, L, eval_prod, eval_mul, eval_C, eval_sub, eval_X, div_eq_mul_inv]
  exact Finset.prod_congr rfl fun j _ => mul_comm _ _

lemma chartLPoly_degree (a : Fin g → K) (i : Fin g) :
    (chartLPoly a i).natDegree ≤ g - 1 := by
  unfold chartLPoly
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro j _
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
    _ = g - 1 := by simp

private lemma chart_interpolate {S : Fin g → Finset K} {a : Fin g → K}
    (hg : 0 < g) (ha : Good S a) (c : Fin g → K) (x : K) :
    (chartNormalized c).eval x = V a (chartWeight a c) x := by
  -- Subtract the monic nodal polynomial before interpolating at the nodes.
  let N := Lagrange.nodal Finset.univ a
  let R := ∑ i, C (chartWeight a c i) * chartLPoly a i
  have hN : IsMonicOfDegree N g :=
    ⟨by simp [N, Lagrange.natDegree_nodal], Lagrange.nodal_monic⟩
  have hR (y : K) : R.eval y = ∑ i, chartWeight a c i * L a i y := by
    simp only [R, eval_finsetSum, eval_mul, eval_C, chartLPoly_eval]
  have heq : chartNormalized c - N = R := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (chart_nodes_injective ha)
    · intro i
      rw [eval_sub, Lagrange.eval_nodal_at_node (Finset.mem_univ i), sub_zero, hR,
        Finset.sum_eq_single i]
      · exact (div_mul_cancel₀ _ (chart_L_ne_zero ha i)).symm
      · intro j _ hj
        rw [chart_L_at_other hj.symm, mul_zero]
      · simp
    · rw [Fintype.card_fin, max_lt_iff]
      refine ⟨(chartNormalized_monic hg c).natDegree_sub_lt (Nat.ne_of_gt hg) hN, ?_⟩
      apply Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := g - 1) ?_) (by omega)
      intro i _
      exact (natDegree_C_mul_le _ _).trans (chartLPoly_degree a i)
  have h := congrArg (eval x) (sub_eq_iff_eq_add.mp heq)
  simpa only [eval_add, hR, N, Lagrange.eval_nodal, H, V, add_comm] using h

private def chartLinear (a : Fin g → K) : (Fin g → K) →ₗ[K] (Fin g → K) where
  toFun c i := (chartTail c).eval (a i) / L a i (a i)
  map_add' c d := by
    ext i
    simp only [Pi.add_apply, chartTail, eval_finsetSum, eval_smul, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, add_div]
  map_smul' r c := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, chartTail, eval_finsetSum, eval_smul,
      mul_assoc, ← Finset.mul_sum, mul_div_assoc]

private lemma chartWeight_surjective {S : Fin g → Finset K} {a : Fin g → K}
    (hg : 0 < g) (ha : Good S a) : Function.Surjective (chartWeight a) := by
  have hlin : Function.Injective (chartLinear a) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have ht : chartTail c = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (chart_nodes_injective ha)
      · intro i
        have h := congrFun hc i
        change (chartTail c).eval (a i) / L a i (a i) = 0 at h
        exact (div_eq_zero_iff.mp h).resolve_right (chart_L_ne_zero ha i)
      · simpa using chartTail_degree hg c
    have hidx : Function.Injective (fun i : Fin g => g - (i.val + 1)) := by
      intro i j hij
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      dsimp at hij
      omega
    have hind := (chartSequence K).linearIndependent.comp _ hidx
    funext i
    exact (linearIndependent_iff'.mp hind) Finset.univ c ht i (Finset.mem_univ i)
  -- The linear part is an endomorphism of the finite-dimensional coordinate space.
  have hs := LinearMap.injective_iff_surjective.mp hlin
  intro w
  obtain ⟨c, hc⟩ := hs (fun i => w i - (chartTrace K g).eval (a i) / L a i (a i))
  refine ⟨c, ?_⟩
  funext i
  have hi := congrFun hc i
  change (chartTail c).eval (a i) / L a i (a i) = _ at hi
  simp only [chartWeight, chartNormalized, eval_add, add_div, hi]
  ring

private def chartSubstitution (a : Fin g → K) (i : Fin g) : MvPolynomial (Fin g) K :=
  MvPolynomial.C ((chartTrace K g).eval (a i) / L a i (a i)) +
    ∑ j, MvPolynomial.X j *
      MvPolynomial.C (((chartSequence K) (g - (j.val + 1))).eval (a i) / L a i (a i))

private lemma chart_eval_substitution (a c : Fin g → K) (i : Fin g) :
    MvPolynomial.eval c (chartSubstitution a i) = chartWeight a c i := by
  simp only [chartSubstitution, chartWeight, chartNormalized, chartTail, map_add, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, eval_add, eval_finsetSum, eval_smul, smul_eq_mul,
    div_eq_mul_inv]
  rw [add_mul, Finset.sum_mul]
  simp only [mul_assoc]

theorem chart :
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : ℕ), 0 < g →
    ∀ (a : Fin g → K), Good (fun i => traces K (i.val + 2)) a →
    ∃ e : K[X] → (Fin g → K), (∀ f, Pal g f → Represents a (e f) f) ∧
      (∀ f q, Pal g f → Pal g q → e f = e q → f = q) ∧
      ∀ D : MvPolynomial (Fin g) K, D ≠ 0 →
        ∃ B : MvPolynomial (Fin g) K, B ≠ 0 ∧ ∀ f, Pal g f →
          MvPolynomial.eval (coeffs g f) B ≠ 0 → MvPolynomial.eval (e f) D ≠ 0 := by
  intro K _ _ _ g hg a ha
  let e := fun f : K[X] => chartWeight a (coeffs g f)
  have hrep (f : K[X]) (hf : Pal g f) : Represents a (e f) f := by
    intro z hz
    rw [chart_pal_eval hg hf hz, chart_interpolate hg ha]
  refine ⟨e, hrep, ?_, ?_⟩
  · intro f q hf hq he
    apply Polynomial.funext
    intro z
    by_cases hz : z = 0
    · subst z
      have hconst (p : K[X]) (hp : Pal g p) : p.coeff 0 = 1 := by
        rw [hp.2.2 0 (by omega), Nat.sub_zero, ← hp.2.1, hp.1.coeff_natDegree]
      rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, hconst _ hf, hconst _ hq]
    · rw [hrep f hf z hz, hrep q hq z hz, he]
  · intro D hD
    let B := MvPolynomial.eval₂ MvPolynomial.C (chartSubstitution a) D
    have hB (c : Fin g → K) : MvPolynomial.eval c B =
        MvPolynomial.eval (chartWeight a c) D := by
      have hC : (MvPolynomial.eval c).comp MvPolynomial.C = RingHom.id K :=
        RingHom.ext fun x => MvPolynomial.eval_C x
      rw [MvPolynomial.eval_eval₂, hC]
      simp_rw [chart_eval_substitution, MvPolynomial.eval₂_id]
    refine ⟨B, ?_, fun f _ h => ?_⟩
    · intro hb
      apply hD
      apply MvPolynomial.funext
      intro w
      obtain ⟨c, rfl⟩ := chartWeight_surjective hg ha w
      rw [← hB, hb, map_zero, map_zero]
    · exact hB _ ▸ h

end SZ
