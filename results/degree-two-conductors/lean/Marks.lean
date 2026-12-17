import Reduction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace KPR

/-- A grid with spacing `10*h` has a point at distance at least `4*h`
from every one of a finite list of marks. -/
private theorem exists_avoiding_marks {ι : Type*} [Fintype ι]
    (roots : ι → ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ k : ℕ, k ≤ Fintype.card ι ∧ ∀ i, 4 * h ≤ |10 * (k : ℝ) * h - roots i| := by
  classical
  by_contra! hn
  choose bad hbad using fun k : Fin (Fintype.card ι + 1) =>
    hn k.val (Nat.le_of_lt_succ k.isLt)
  have hinj : Function.Injective bad := by
    intro k l heq
    by_contra hne
    have hval : k.val ≠ l.val := fun e => hne (Fin.ext e)
    have hd : 1 ≤ |(k.val : ℝ) - (l.val : ℝ)| := by
      rcases lt_or_gt_of_ne hval with hkl | hlk
      · have hcast : (k.val : ℝ) + 1 ≤ l.val := by
          exact_mod_cast Nat.succ_le_of_lt hkl
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hcast : (l.val : ℝ) + 1 ≤ k.val := by
          exact_mod_cast Nat.succ_le_of_lt hlk
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hsep : 10 * h ≤ |10 * (k.val : ℝ) * h - 10 * (l.val : ℝ) * h| := by
      rw [show 10 * (k.val : ℝ) * h - 10 * (l.val : ℝ) * h =
        (10 * h) * ((k.val : ℝ) - (l.val : ℝ)) by ring, abs_mul,
        abs_of_pos (show 0 < 10 * h by positivity)]
      calc
        10 * h = (10 * h) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
    have ht := abs_sub_le (10 * (k.val : ℝ) * h) (roots (bad k)) (10 * (l.val : ℝ) * h)
    rw [abs_sub_comm (roots (bad k)) (10 * (l.val : ℝ) * h)] at ht
    have hl := hbad l
    rw [← heq] at hl
    linarith [hbad k]
  have hc := Fintype.card_le_of_injective bad hinj
  simp at hc

/-- Avoiding the root by `4*h` at the center gives a slope bound
on the interval of radius `3*h`. Zero slopes require no root. -/
private theorem slope_at_mark {h a b x u : ℝ}
    (hroot : 4 * h ≤ |x - (-b / a)|) (hu : |u - x| ≤ 3 * h) :
    h * |a| ≤ |a * u + b| := by
  by_cases ha : a = 0
  · simp [ha]
  have hdist : h ≤ |u - (-b / a)| := by
    have ht := abs_sub_le x u (-b / a)
    rw [abs_sub_comm x u] at ht
    linarith
  calc
    h * |a| = |a| * h := by ring
    _ ≤ |a| * |u - (-b / a)| := mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
    _ = |a * (u - (-b / a))| := (abs_mul _ _).symm
    _ = |a * u + b| := by
      congr 1
      field_simp; ring

/-- The constant for simultaneous marks is independent of the family. -/
noncomputable def markConstant (h : ℝ) : ℝ := 1 + (1 + 23 * h) / h + (1 + 23 * h)

theorem markConstant_pos {h : ℝ} (hh : 0 < h) : 0 < markConstant h := by
  unfold markConstant
  positivity

/-- The determinant identity bounds a row from below once its slope
is controlled by its evaluation. -/
private theorem row_at_mark {h B n a b c d u : ℝ}
    (hh : 0 < h) (hB : 2 ≤ B) (hn : 1 ≤ n) (hu : |u| ≤ 23 * h * n)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B)
    (hdet : |a * d - b * c| = 1) (hslope : h * |a| ≤ |a * u + b|) :
    (markConstant h * B * n)⁻¹ ≤ |a * u + b| ∧
      |a * u + b| ≤ markConstant h * B * n := by
  have hB0 : 0 ≤ B := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hBN : B ≤ B * n := by
    simpa using mul_le_mul_of_nonneg_left hn hB0
  have upper (v w : ℝ) (hv : |v| ≤ B) (hw : |w| ≤ B) :
      |v * u + w| ≤ (1 + 23 * h) * B * n := by
    calc
      |v * u + w| ≤ |v * u| + |w| := abs_add_le _ _
      _ = |v| * |u| + |w| := by rw [abs_mul]
      _ ≤ B * (23 * h * n) + B :=
        add_le_add (mul_le_mul hv hu (abs_nonneg _) hB0) hw
      _ ≤ B * (23 * h * n) + B * n := add_le_add (le_refl _) hBN
      _ = (1 + 23 * h) * B * n := by ring
  have hdet_bound : 1 ≤ |a| * |c * u + d| + |c| * |a * u + b| := by
    calc
      1 = |a * d - b * c| := hdet.symm
      _ = |a * (c * u + d) - c * (a * u + b)| := by congr 1; ring
      _ ≤ _ := by
        simpa only [abs_mul] using abs_sub (a * (c * u + d)) (c * (a * u + b))
  have hs : |a| ≤ |a * u + b| / h :=
    (le_div_iff₀ hh).2 (by simpa [mul_comm] using hslope)
  have hcoef : ((1 + 23 * h) / h) * B * n + B ≤ markConstant h * B * n := by
    calc
      _ ≤ ((1 + 23 * h) / h) * B * n + B * n := add_le_add (le_refl _) hBN
      _ ≤ ((1 + 23 * h) / h) * B * n + B * n + (1 + 23 * h) * B * n :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by unfold markConstant; ring
  have hprod : 1 ≤ (markConstant h * B * n) * |a * u + b| := by
    calc
      1 ≤ |a| * |c * u + d| + |c| * |a * u + b| := hdet_bound
      _ ≤ (|a * u + b| / h) * ((1 + 23 * h) * B * n) + B * |a * u + b| :=
        add_le_add (mul_le_mul hs (upper c d hc hd) (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
      _ = (((1 + 23 * h) / h) * B * n + B) * |a * u + b| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  have hpos : 0 < markConstant h * B * n := by
    have := markConstant_pos hh
    positivity
  constructor
  · rw [← one_div]
    exact (div_le_iff₀ hpos).2 (by simpa [mul_comm] using hprod)
  · refine (upper a b ha hb).trans ?_
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB0) hn0
    unfold markConstant
    have : 0 ≤ (1 + 23 * h) / h := by positivity
    linarith

/-- For a family of at most `N` determinant-one matrices with entries
bounded by `B`, all row evaluations on one interval of radius `3*h`
have absolute value between `(K*B*N)⁻¹` and `K*B*N`.
The interval center is `m*h` with `m ≤ 20*N`. -/
theorem exists_marks {ι : Type*} [Fintype ι] {h B : ℝ} {N : ℕ}
    (hh : 0 < h) (hB : 2 ≤ B) (hN : 1 ≤ N) (hcard : Fintype.card ι ≤ N)
    (M : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ i, (M i).det = 1)
    (hentry : ∀ i r s, |M i r s| ≤ B) :
    ∃ m : ℕ, m ≤ 20 * N ∧
      ∀ u : ℝ, |u - (m : ℝ) * h| ≤ 3 * h → ∀ i r,
        (markConstant h * B * (N : ℝ))⁻¹ ≤ |M i r 0 * u + M i r 1| ∧
          |M i r 0 * u + M i r 1| ≤ markConstant h * B * (N : ℝ) := by
  classical
  -- A zero slope is assigned the extra mark 0, which is harmless.
  let roots : ι × Fin 2 → ℝ := fun p => -(M p.1 p.2 1) / (M p.1 p.2 0)
  obtain ⟨k, hk, hroot⟩ := exists_avoiding_marks roots hh
  have hkN : k ≤ 2 * N := by
    simp only [Fintype.card_prod, Fintype.card_fin] at hk
    omega
  have hm : 10 * k ≤ 20 * N := by omega
  refine ⟨10 * k, hm, ?_⟩
  intro u hu i r
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmR : (10 * (k : ℝ)) ≤ 20 * (N : ℝ) := by exact_mod_cast hm
  have hu' : |u - 10 * (k : ℝ) * h| ≤ 3 * h := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hu
  have habs : |u| ≤ 23 * h * (N : ℝ) := by
    have ht := abs_sub_le u (10 * (k : ℝ) * h) 0
    rw [sub_zero, sub_zero, abs_of_nonneg (show 0 ≤ 10 * (k : ℝ) * h by positivity)] at ht
    have hmH := mul_le_mul_of_nonneg_right hmR hh.le
    have hhN := mul_le_mul_of_nonneg_left hNr (show 0 ≤ 3 * h by positivity)
    nlinarith only [ht, hu', hmH, hhN]
  have hsl (s : Fin 2) : h * |M i s 0| ≤ |M i s 0 * u + M i s 1| :=
    slope_at_mark (hroot (i, s)) hu'
  have hD := hdet i
  rw [Matrix.det_fin_two] at hD
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · exact row_at_mark hh hB hNr habs (hentry i 0 0) (hentry i 0 1)
      (hentry i 1 0) (hentry i 1 1) (by rw [hD]; norm_num) (hsl 0)
  · exact row_at_mark hh hB hNr habs (hentry i 1 0) (hentry i 1 1)
      (hentry i 0 0) (hentry i 0 1) (by
        rw [show M i 1 0 * M i 0 1 - M i 1 1 * M i 0 0 =
          -(M i 0 0 * M i 1 1 - M i 0 1 * M i 1 0) by ring, hD]
        norm_num) (hsl 1)

universe v

/-- The uniform formulation with the constant chosen before the family. -/
theorem exists_marks_uniform (h : ℝ) (hh : 0 < h) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type v} [Fintype ι] {N : ℕ} {B : ℝ},
      2 ≤ B → 1 ≤ N → Fintype.card ι ≤ N →
      ∀ (M : ι → Matrix (Fin 2) (Fin 2) ℝ), (∀ i, (M i).det = 1) →
      (∀ i r s, |M i r s| ≤ B) →
      ∃ m : ℕ, m ≤ 20 * N ∧
        ∀ u : ℝ, |u - (m : ℝ) * h| ≤ 3 * h → ∀ i r,
          (K * B * (N : ℝ))⁻¹ ≤ |M i r 0 * u + M i r 1| ∧
            |M i r 0 * u + M i r 1| ≤ K * B * (N : ℝ) := by
  refine ⟨markConstant h, markConstant_pos hh, ?_⟩
  intro ι inst N B hB hN hcard M hdet hentry
  exact exists_marks hh hB hN hcard M hdet hentry

#print axioms KPR.markConstant_pos
#print axioms KPR.exists_marks
#print axioms KPR.exists_marks_uniform

end KPR
