import DW.CorePair
import DW.CoreDet

/-! `limDet` and `tileDet` are proportional as soon as `tileDet` is not identically zero. -/

open Finset PowerSeries

namespace DW

/-- The sequence satisfying the recursion with given first two terms. -/
noncomputable def seq (f0 f1 : ℚ⟦X⟧) (m : ℕ) : ℚ⟦X⟧ := P m * f1 + Q m * f0

theorem seq_zero (f0 f1 : ℚ⟦X⟧) : seq f0 f1 0 = f0 := by simp [seq, P_zero, Q_zero]
theorem seq_one (f0 f1 : ℚ⟦X⟧) : seq f0 f1 1 = f1 := by simp [seq, P_succ, Q_succ, P_zero, Q_zero]

theorem seq_succ_succ (f0 f1 : ℚ⟦X⟧) (m : ℕ) :
    seq f0 f1 (m + 2) = tau * seq f0 f1 (m + 1) - X ^ 2 * seq f0 f1 m := by
  simp only [seq, P_succ, Q_succ]; ring

theorem seq_rec (f0 f1 : ℚ⟦X⟧) : Rec (seq f0 f1) := seq_succ_succ f0 f1

theorem Rec.eq_seq {F : ℕ → ℚ⟦X⟧} (h : Rec F) : F = seq (F 0) (F 1) := by
  funext m
  induction m using Nat.twoStepInduction with
  | zero => rw [seq_zero]
  | one => rw [seq_one]
  | more m h0 h1 => rw [h m, seq_succ_succ, ← h0, ← h1]

theorem Rec.shift {F : ℕ → ℚ⟦X⟧} (h : Rec F) : Rec (fun m => F (m + 1)) := fun m => h (m + 1)

/-- Coordinates of the columns of `limDet`. -/
noncomputable def cP (N : ℕ) (j : Fin (N + 1)) : ℚ⟦X⟧ :=
  if (j : ℕ) < N then pA N (Pi.single (j : ℕ) 1) else 0
noncomputable def cQ (N : ℕ) (j : Fin (N + 1)) : ℚ⟦X⟧ :=
  if (j : ℕ) < N then qA N (Pi.single (j : ℕ) 1) else 1

theorem limCol_eq (N : ℕ) (F : ℕ → ℚ⟦X⟧) (j : Fin (N + 1)) :
    limCol (N + 1) F j = cP N j * F 1 + cQ N j * F 0 := by
  unfold limCol cP cQ
  by_cases h : (j : ℕ) < N
  · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_left h, show N + 1 - 2 = N - 1 by omega]
    have h1 : pA N (Pi.single (j : ℕ) 1) = X ^ (j : ℕ) := by
      unfold pA
      rw [sum_eq_single (j : ℕ)]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hn; exact absurd (mem_range.mpr h) hn
    have h2 : ∀ l, rA N (Pi.single (j : ℕ) 1) l = Mat (N - 1) l j := by
      intro l
      unfold rA
      rw [sum_eq_single (j : ℕ)]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hn; exact absurd (mem_range.mpr h) hn
    rw [h1, qA, sum_mul]
    simp only [h2]
  · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right h, zero_mul, zero_add, one_mul]

theorem col_pair (N : ℕ) (j k : Fin (N + 1)) :
    coeff N ((1 - X ^ (2 * ((k : ℕ) + 1))) * (cP N j * Q (N - k) - cQ N j * P (N - k))) = 0 := by
  have hk : (k : ℕ) + 1 = N + 1 - (N - k) := by omega
  rw [hk]
  unfold cP cQ
  split_ifs
  · exact space_pair N _ _ (Nat.sub_le _ _)
  · rw [zero_mul, one_mul, zero_sub, mul_neg, map_neg, unit_pair N _ (Nat.sub_le _ _), neg_zero]

noncomputable abbrev lD (n : ℕ) (f0 f1 : ℚ⟦X⟧) : ℚ := limDet n (seq f0 f1)
noncomputable abbrev tD (n : ℕ) (f0 f1 : ℚ⟦X⟧) : ℚ := tileDet n (seq f0 f1)

theorem lD_eq (N : ℕ) (f0 f1 : ℚ⟦X⟧) :
    lD (N + 1) f0 f1 = cdet (N + 1) (fun j => cP N j * f1 + cQ N j * f0) := by
  simp only [lD, limDet, cdet, limCol_eq, seq_zero, seq_one]

theorem tD_eq (N : ℕ) (f0 f1 : ℚ⟦X⟧) : tD (N + 1) f0 f1
    = cdet (N + 1) (fun k => (1 - X ^ (2 * ((k : ℕ) + 1))) * (P (N - k) * f1 + Q (N - k) * f0)) := by
  simp only [tD, tileDet, cdet, seq, Nat.add_sub_cancel]
  congr 1
  ext r k
  simp only [Matrix.of_apply]
  rw [mul_comm]

theorem transversal (N : ℕ) (f0 f1 g0 g1 : ℚ⟦X⟧) (hw : constantCoeff (f1 * g0 - g1 * f0) ≠ 0) :
    lD (N + 1) f0 f1 * tD (N + 1) g0 g1 = lD (N + 1) g0 g1 * tD (N + 1) f0 f1 := by
  set w := f1 * g0 - g1 * f0 with hwdef
  have hi : w * w⁻¹ = 1 := PowerSeries.mul_inv_cancel w hw
  have hc : constantCoeff w⁻¹ ≠ 0 := by
    rw [PowerSeries.constantCoeff_inv]; exact inv_ne_zero hw
  have h1 := cdet_pair_eq N (fun j => cP N j * f1 + cQ N j * f0)
    (fun k => w⁻¹ * ((1 - X ^ (2 * ((k : ℕ) + 1))) * (P (N - k) * g1 + Q (N - k) * g0)))
    (fun j => w⁻¹ * (cP N j * g1 + cQ N j * g0))
    (fun k => (1 - X ^ (2 * ((k : ℕ) + 1))) * (P (N - k) * f1 + Q (N - k) * f0)) ?_
  · rw [cdet_smul, cdet_smul, ← lD_eq, ← lD_eq, ← tD_eq, ← tD_eq] at h1
    refine mul_left_cancel₀ (toeplitz_ne (N + 1) _ hc) ?_
    linarith
  · intro j k
    rw [← sub_eq_zero, ← map_sub, ← col_pair N j k]
    congr 1
    calc _ = (1 - X ^ (2 * ((k : ℕ) + 1))) * (cP N j * Q (N - k) - cQ N j * P (N - k))
              * (w * w⁻¹) := by rw [hwdef]; ring
      _ = _ := by rw [hi, mul_one]

theorem cdet_continuous (n : ℕ) (u v : Fin n → ℚ⟦X⟧) :
    Continuous fun e : ℚ => cdet n (fun j => u j + C e * v j) := by
  unfold cdet
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun r j => ?_
  simp only [Matrix.of_apply, map_add, coeff_C_mul]
  fun_prop

/-- The transversality assumption can be dropped if `g1` has constant term `1`. -/
theorem cross (N : ℕ) (f0 f1 g0 g1 : ℚ⟦X⟧) (hg : constantCoeff g1 = 1) :
    lD (N + 1) f0 f1 * tD (N + 1) g0 g1 = lD (N + 1) g0 g1 * tD (N + 1) f0 f1 := by
  have hl : Continuous fun e : ℚ => lD (N + 1) (f0 + C e) f1 := by
    have := cdet_continuous (N + 1) (fun j => cP N j * f1 + cQ N j * f0) (fun j => cQ N j)
    refine this.congr fun e => ?_
    rw [lD_eq]; congr 1; funext j; ring
  have ht : Continuous fun e : ℚ => tD (N + 1) (f0 + C e) f1 := by
    have := cdet_continuous (N + 1)
      (fun k => (1 - X ^ (2 * ((k : ℕ) + 1))) * (P (N - k) * f1 + Q (N - k) * f0))
      (fun k => (1 - X ^ (2 * ((k : ℕ) + 1))) * Q (N - k))
    refine this.congr fun e => ?_
    rw [tD_eq]; congr 1; funext j; ring
  set c : ℚ := constantCoeff (f1 * g0 - g1 * f0) with hc
  have key := Continuous.ext_on (dense_compl_singleton c)
    (hl.mul (continuous_const (y := tD (N + 1) g0 g1)))
    ((continuous_const (y := lD (N + 1) g0 g1)).mul ht) (fun e he => ?_)
  · simpa using congrFun key 0
  · refine transversal N _ _ _ _ ?_
    have : constantCoeff (f1 * g0 - g1 * (f0 + C e)) = c - e := by
      rw [hc]; simp only [map_sub, map_mul, map_add, hg, constantCoeff_C]; ring
    rw [this]
    exact sub_ne_zero.mpr fun h => he h.symm

theorem prop_of_ne (N : ℕ) (g0 g1 : ℚ⟦X⟧) (hg : constantCoeff g1 = 1)
    (h : tD (N + 1) g0 g1 ≠ 0) : ∃ c : ℚ, ∀ F, Rec F → limDet (N + 1) F = c * tileDet (N + 1) F := by
  refine ⟨lD (N + 1) g0 g1 / tD (N + 1) g0 g1, fun F hF => ?_⟩
  have := cross N (F 0) (F 1) g0 g1 hg
  simp only [lD, tD] at this h ⊢
  rw [← hF.eq_seq] at this
  field_simp
  exact this

/-- The limit determinant of the shifted sequence `1, 1 - 4 X + X², …` does not vanish. -/
theorem limDet_shift_ne (n : ℕ) : limDet n (fun m => seq 0 1 (m + 1)) ≠ 0 := by
  cases n with
  | zero => simp [limDet]
  | succ N =>
    have e1 : (fun m => seq 0 1 (m + 1)) 0 = 1 := seq_one _ _
    have e2 : (fun m => seq 0 1 (m + 1)) 1 = tau := by
      change seq 0 1 (1 + 1) = tau
      rw [show 1 + 1 = 0 + 2 from rfl, seq_succ_succ, seq_zero, zero_add, seq_one]; ring
    generalize (fun m => seq 0 1 (m + 1)) = G at *
    intro h
    obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    -- the entries below the first row
    have hv1 : ∀ j : Fin N, v j.castSucc = 0 := by
      cases N with
      | zero => exact fun j => j.elim0
      | succ d =>
        have hx : (fun j : Fin (d + 1) => v j.castSucc) = 0 := by
          refine matBlock_inj d _ (funext fun i => ?_)
          have h1 := congrFun h0 i.succ
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at h1 ⊢
          rw [Fin.sum_univ_castSucc] at h1
          have hlast : coeff ((i.succ : Fin (d + 2)) : ℕ)
              (limCol (d + 1 + 1) G (Fin.last (d + 1) : Fin (d + 2))) = 0 := by
            unfold limCol
            rw [ite_eq_right (by simp), e1, coeff_one, ite_eq_right (by simp)]
          rw [hlast, zero_mul, add_zero] at h1
          rw [Pi.zero_apply] at h1 ⊢
          rw [← neg_eq_zero, ← h1, ← sum_neg_distrib]
          refine sum_congr rfl fun j _ => ?_
          rw [← neg_mul]
          congr 1
          unfold limCol
          rw [ite_eq_left (by rw [Fin.val_castSucc]; omega), e1, e2]
          simp only [mul_one, Fin.val_succ, Fin.val_castSucc, matBlock, Matrix.of_apply]
          rw [map_add, map_sum, coeff_X_pow_mul']
          have hs : ∑ l ∈ range (d + 1 + 1 - 2),
              coeff ((i : ℕ) + 1) (C (Mat (d + 1 + 1 - 2) l j) * X ^ (l + 1)) = Mat d i j := by
            simp only [show d + 1 + 1 - 2 = d by omega, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
              mul_zero, Nat.add_right_cancel_iff]
            rw [sum_ite_eq]
            split_ifs with h
            · rfl
            · exact (Mat_eq_zero d i j fun h' => h (mem_range.mpr h'.1)).symm
          rw [hs]
          have ht : ∀ a, coeff a tau
              = (if a = 0 then 1 else 0) - (if a = 1 then 4 else 0) + if a = 2 then 1 else 0 := by
            intro a
            have : tau = 1 - C 4 * X ^ 1 + X ^ 2 := by unfold tau; rw [pow_one]; rfl
            rw [this, map_add, map_sub, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X_pow]
            simp
          rw [ht]
          simp only [Fin.ext_iff]
          split_ifs <;> first | (exfalso; omega) | ring
        exact fun j => congrFun hx j
    apply hv
    funext j
    refine Fin.lastCases ?_ (fun j => hv1 j) j
    have h1 := congrFun h0 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at h1
    rw [Fin.sum_univ_castSucc, sum_eq_zero (fun j _ => by rw [hv1 j, mul_zero]), zero_add] at h1
    unfold limCol at h1
    rw [ite_eq_right (by simp), e1] at h1
    simpa using h1

end DW
