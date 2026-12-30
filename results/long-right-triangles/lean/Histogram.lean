import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Finite histogram estimates.
All weights below are real. The application to a disintegration and
the limiting small-arc estimate are separate. -/
open Finset
namespace Graham.Histogram

/-- Bin mass w i b is *unnormalized* in coset i, of mass
1/m. A centre in b keeps N b. No measurable selection is needed. -/
theorem centres {B : Type} [Fintype B] [DecidableEq B] {m : ℕ} (hm : 0 < m)
    (w : Fin m → B → ℝ) (pos : ∀ i b, 0 ≤ w i b) (mass : ∀ i, ∑ b, w i b = 1/m)
    (N : B → Finset B) (size : ∀ b, (N b).card ≤ 3) :
    ∃ T : Finset B, T.card ≤ 3*m ∧
      (∑ i, ∑ c ∈ univ \ T, w i c) ≤
        m * ∑ i, ∑ b, w i b * ∑ c ∈ univ \ N b, w i c := by
  let miss (i : Fin m) (b : B) := ∑ c ∈ univ \ N b, w i c
  have pick (i : Fin m) : ∃ b, miss i b ≤ m * ∑ j, w i j * miss i j := by
    have mp : (0:ℝ) < m := by exact_mod_cast hm
    have ex : univ.Nonempty (α := B) := by
      by_contra h
      have z := not_nonempty_iff_eq_empty.mp h
      have a := mass i
      rw [z,sum_empty] at a
      exact (ne_of_gt (by positivity : (0:ℝ) < 1/m)) a.symm
    obtain ⟨b,_,h⟩ := exists_min_image univ (miss i) ex
    have le := sum_le_sum (s := univ) fun j hj => mul_le_mul_of_nonneg_left (h j hj) (pos i j)
    rw [← sum_mul,mass] at le
    exact ⟨b,by rw [one_div,inv_mul_le_iff₀ mp] at le; exact le⟩
  choose b hb using pick
  let T := univ.biUnion fun i => N (b i)
  refine ⟨T,?_,?_⟩
  · calc
      _ ≤ ∑ i, (N (b i)).card := card_biUnion_le
      _ ≤ ∑ _i : Fin m, 3 := sum_le_sum fun i _ => size _
      _ = _ := by simp [mul_comm]
  rw [mul_sum]
  refine sum_le_sum fun i _ => le_trans ?_ (hb i)
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => pos i j)
  exact sdiff_subset_sdiff (Subset.refl _) (subset_biUnion_of_mem (fun j => N (b j)) (mem_univ i))

/-- The same list loses at most the total absolute error.
One may maximize again after conditioning down. -/
theorem retain {B : Type} [Fintype B] (x y : B → ℝ) (T : Finset B) :
    (∑ b ∈ T, x b) - (∑ b, |x b - y b|) ≤ ∑ b ∈ T, y b := by
  rw [sub_le_comm,← sum_sub_distrib]
  exact (sum_le_sum fun b _ => le_abs_self (x b-y b)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)

/-- Replacing any retained list by the heaviest list of
allowed size never decreases its mass. -/
theorem top {B : Type} [Fintype B] (m : ℕ) (w : B → ℝ) :
    ∃ T : Finset B, T.card ≤ 3*m ∧
      ∀ S : Finset B, S.card ≤ 3*m → (∑ i ∈ S, w i) ≤ ∑ i ∈ T, w i := by
  classical
  let U := univ.filter (fun S : Finset B => S.card ≤ 3*m)
  have h : U.Nonempty := ⟨∅,by simp [U]⟩
  obtain ⟨T,hT,best⟩ := exists_max_image U (fun S => ∑ i ∈ S, w i) h
  exact ⟨T,(mem_filter.mp hT).2,fun S hs => best S (mem_filter.mpr ⟨mem_univ _,hs⟩)⟩

open MeasureTheory

/-- Linearize the square at .96/(9m²) before integrating.
Lists of fewer than 9m² pairs may be padded with zeros. -/
theorem collision {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) (p : Ω → Fin (9*m^2) → ℝ)
    (mass : Integrable (fun ω => ∑ i, p ω i) μ)
    (sq : Integrable (fun ω => ∑ i, (p ω i)^2) μ)
    (kept : 0.96 ≤ ∫ ω, (∑ i, p ω i) ∂μ) :
    6 / (10000 * (m:ℝ)^2) < 0.96^2 / (9 * (m:ℝ)^2) ∧
    0.96^2 / (9 * (m:ℝ)^2) ≤ ∫ ω, (∑ i, (p ω i)^2) ∂μ := by
  let a : ℝ := 0.96 / (9 * (m:ℝ)^2)
  have h : (∫ ω, (2*a*(∑ i, p ω i) - 9*(m:ℝ)^2*a^2) ∂μ) ≤
      ∫ ω, (∑ i, (p ω i)^2) ∂μ := by
    apply integral_mono ((mass.const_mul (2*a)).sub (integrable_const _)) sq
    intro ω
    simp only [Pi.sub_apply]
    have eq : (9*(m:ℝ)^2*a^2) = ∑ _ : Fin (9*m^2), a^2 := by simp
    rw [eq,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (p ω i-a)]
  rw [integral_sub (mass.const_mul (2*a)) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at h
  constructor
  · field_simp; norm_num
  calc
    _ = 2*a*0.96 - 9*(m:ℝ)^2*a^2 := by unfold a; field_simp; ring
    _ ≤ _ := le_trans (sub_le_sub (mul_le_mul_of_nonneg_left kept (by unfold a; positivity)) le_rfl) h

#print axioms centres
#print axioms retain
#print axioms top
#print axioms collision
end Graham.Histogram
