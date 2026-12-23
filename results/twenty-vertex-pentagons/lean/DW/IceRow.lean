import DW.IceKer

/-! # Summing one column of the ice model row by row -/

open PowerSeries

namespace DW.IceP

/-- The alternating sum of the contractions, for `A` arrivals with monomial `p`. -/
noncomputable def T (A : ℕ) (p : P) : P :=
  ∑ i ∈ Finset.range A, (-1) ^ i * (∏ j ∈ Finset.range i, z j) * ph i p

noncomputable def Sp (D : ℕ) : P := ∏ j ∈ Finset.range D, s j

theorem Sp_succ (D : ℕ) : Sp (D + 1) = Sp D * s D := Finset.prod_range_succ _ _

/-- The closed forms after `A` arrivals. -/
structure St (A : ℕ) (Zr Q Hh : P) : Prop where
  hQ : Q = T A Zr
  hH : Hh = (-1) ^ A * (∏ j ∈ Finset.range A, z j) * Zr
  fix : ∀ i, A ≤ i → ph i Zr = Zr
  lowQ : ∀ i, A ≤ i + 1 → sg i Q = Q
  lowH : ∀ i, A ≤ i → sg i Hh = Hh
  div : ∀ i, i < A → ps i Zr = 0

theorem St.Q0 {Zr Q Hh : P} (h : St 0 Zr Q Hh) : Q = 0 := by rw [h.hQ]; simp [T]

theorem sg_ne {i j : ℕ} (b : Bool) (h : j ≠ i) (h' : j ≠ i + 1) :
    sg i (MvPolynomial.X (j, b)) = MvPolynomial.X (j, b) := by rw [sg_X, sw_ne h h']

theorem St.init : St 0 1 0 1 := by
  constructor <;> simp [T]

theorem St.step {A : ℕ} {Zr Q Hh : P} (h : St A Zr Q Hh) {e : ℕ} (he : e ≠ 0) :
    St (A + 1) (Zr * z A ^ e) (Q * z (A - 1) ^ e + Hh) (- Hh * z A ^ (e + 1)) := by
  constructor
  · rw [T, Finset.sum_range_succ, map_mul, h.fix A le_rfl, map_pow, ph_z, h.hH, h.hQ, T, Finset.sum_mul, one_pow, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    obtain ⟨B, rfl⟩ : ∃ B, A = B + 1 := ⟨A - 1, by omega⟩
    rw [map_mul, map_pow, ph_X_gt (by omega), Nat.add_sub_cancel]; ring
  · rw [h.hH, Finset.prod_range_succ]; ring
  · intro i hi
    rw [map_mul, h.fix i (by omega), map_pow, ph_X_lt (by omega)]
  · intro i hi
    rw [map_add, map_mul, h.lowQ i (by omega), h.lowH i (by omega), map_pow]
    rcases A with _ | B
    · rw [h.Q0]; simp
    · rw [sg_ne _ (by omega) (by omega)]
  · intro i hi
    rw [map_mul, map_neg, h.lowH i (by omega), map_pow, sg_ne _ (by omega) (by omega)]
  · intro i hi
    rw [map_mul]
    by_cases hA : i = A
    · subst hA; rw [map_pow, ps_z, zero_pow he, mul_zero]
    · rw [h.div i (by omega), zero_mul]

theorem Nn_mem {D i : ℕ} (hi : i + 1 < D) (q : P) (hq : sg i q = q) :
    q * (z i * s i * s (i + 1) - z i * z (i + 1) * (1 - z i + z i * z (i + 1))) ∈ Nul D := by
  have e : q * (z i * s i * s (i + 1) - z i * z (i + 1) * (1 - z i + z i * z (i + 1))) =
      (MvPolynomial.C (-1 / 2) * q * (z i * z (i + 1) + s i * s (i + 1))) * E i (i + 1) +
      (MvPolynomial.C (-1 / 2) * q * (z (i + 1) * (z (i + 1) - 1))) * rel i +
      (MvPolynomial.C (1 / 2) * q * (s i * (z i + 1))) * rel (i + 1) := by
    have h2 : (MvPolynomial.C (-1 / 2) : P) = - MvPolynomial.C (1 / 2) := by
      rw [← map_neg]; norm_num
    have h1 : (MvPolynomial.C (1 / 2) : P) * 2 = 1 := by
      rw [show (2 : P) = MvPolynomial.C 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num
    rw [h2]
    simp only [E, rel]
    linear_combination (-1 : P) * (q * (z i * s i * s (i + 1) -
      z i * z (i + 1) * (1 - z i + z i * z (i + 1)))) * h1
  rw [e]
  refine add_mem (add_mem (Nul_E hi _ ?_) (Nul_rel (by omega) _)) (Nul_rel hi _)
  simp only [map_mul, map_add, hq, sg_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [show sg i (MvPolynomial.C (-1 / 2)) = MvPolynomial.C (-1 / 2) from (sg i).commutes _]
  ring

/-- One departure from slot `D`, at a row with exponents `f + 1` (east) and `f` (southeast). -/
noncomputable def W1 (f D : ℕ) : P := z D ^ (f + 1) + z D ^ f
/-- Two departures. -/
noncomputable def W2 (f D : ℕ) : P := z D ^ (f + 1) * z (D + 1) ^ f

/-- The invariant: `P1` sums the configurations with the current vertical edge occupied. -/
structure Inv (A e : ℕ) (P1 P0 Q Hh : P) : Prop where
  i1 : P1 * Sp (A - 1) - Q ∈ Nul (A - 1)
  z1 : A = 0 → P1 = 0
  i0 : P0 * Sp A - (Q * z (A - 1) ^ (e + 1) + Hh) ∈ Nul A

theorem sg_pow (i j e : ℕ) (b : Bool) (h : j ≠ i) (h' : j ≠ i + 1) :
    sg i (MvPolynomial.X (j, b) ^ e) = MvPolynomial.X (j, b) ^ e := by rw [map_pow, sg_ne _ h h']

section
variable {A f : ℕ} {Zr Q Hh P1 P0 : P}

theorem claimY (h : St A Zr Q Hh) (I : Inv A (f + 1) P1 P0 Q Hh) :
    (P0 + P1 * W1 f (A - 1)) * Sp A - (Q * z (A - 1) ^ (f + 1) + Hh) ∈ Nul A := by
  obtain ⟨i1, z1, i0⟩ := I
  rcases A with _ | B
  · have := h.Q0; subst this
    rw [z1 rfl]
    simpa using i0
  · simp only [Nat.add_sub_cancel] at *
    have e : (P0 + P1 * W1 f B) * Sp (B + 1) - (Q * z B ^ (f + 1) + Hh) =
        (P0 * Sp (B + 1) - (Q * z B ^ (f + 1 + 1) + Hh)) +
        (P1 * Sp B - Q) * (s B * (z B ^ (f + 1) + z B ^ f)) + (Q * z B ^ f) * rel B := by
      rw [Sp_succ, W1, rel]; ring
    rw [e]
    refine add_mem (add_mem i0 (Nul_mono (Nat.le_succ B) (Nul_mul i1 _ fun i hi => ?_)))
      (Nul_rel (Nat.lt_succ_self B) _)
    simp only [map_mul, map_add, sg_pow i B _ _ (by omega) (by omega),
      sg_ne (i := i) (j := B) _ (by omega) (by omega)]

theorem claimX (h : St A Zr Q Hh) (I : Inv A (f + 1) P1 P0 Q Hh) :
    (P0 * W1 f A + P1 * W2 f (A - 1)) * Sp (A + 1) -
      ((Q * z (A - 1) ^ (f + 1) + Hh) * z A ^ (f + 1) + - Hh * z A ^ (f + 1 + 1)) ∈ Nul (A + 1) := by
  obtain ⟨i1, z1, i0⟩ := I
  have up : ∀ i, i + 1 < A → sg i (s A * (z A ^ (f + 1) + z A ^ f)) =
      s A * (z A ^ (f + 1) + z A ^ f) := fun i hi => by
    simp only [map_mul, map_add, sg_pow i A _ _ (by omega) (by omega),
      sg_ne (i := i) (j := A) _ (by omega) (by omega)]
  have i0' := Nul_mono (Nat.le_succ A) (Nul_mul i0 _ up)
  rcases A with _ | B
  · have := h.Q0; subst this
    rw [z1 rfl]
    refine (congrArg (· ∈ Nul (0 + 1)) ?_).mpr (add_mem i0'
      (Nul_rel (D := 0 + 1) (Nat.lt_succ_self 0) (Hh * z 0 ^ f)))
    rw [Sp_succ, W1, rel]; ring
  · simp only [Nat.add_sub_cancel] at *
    have e : (P0 * W1 f (B + 1) + P1 * W2 f B) * Sp (B + 1 + 1) -
        ((Q * z B ^ (f + 1) + Hh) * z (B + 1) ^ (f + 1) + - Hh * z (B + 1) ^ (f + 1 + 1)) =
        (P0 * Sp (B + 1) - (Q * z B ^ (f + 1 + 1) + Hh)) *
          (s (B + 1) * (z (B + 1) ^ (f + 1) + z (B + 1) ^ f)) +
        (P1 * Sp B - Q) * (s B * s (B + 1) * z B ^ (f + 1) * z (B + 1) ^ f) +
        (Hh * z (B + 1) ^ f + Q * z B ^ (f + 2) * z (B + 1) ^ f) * rel (B + 1) +
        (Q * (z B ^ f * z (B + 1) ^ f)) * (z B * s B * s (B + 1) -
          z B * z (B + 1) * (1 - z B + z B * z (B + 1))) := by
      rw [Sp_succ, Sp_succ, W1, W2, rel]; ring
    rw [e]
    refine add_mem (add_mem (add_mem i0' (Nul_mono (by omega) (Nul_mul i1 _ fun i hi => ?_)))
      (Nul_rel (Nat.lt_succ_self _) _)) (Nn_mem (by omega) _ ?_)
    · simp only [map_mul, sg_pow i B _ _ (by omega) (by omega),
        sg_pow i (B + 1) _ _ (by omega) (by omega), sg_ne (i := i) (j := B) _ (by omega) (by omega),
        sg_ne (i := i) (j := B + 1) _ (by omega) (by omega)]
    · simp only [map_mul, map_pow, h.lowQ B le_rfl, sg_X, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ring

theorem claimV (h : St A Zr Q Hh) (I : Inv A (f + 1) P1 P0 Q Hh) :
    (P0 * W2 f A) * Sp (A + 1 + 1) -
      (((Q * z (A - 1) ^ (f + 1) + Hh) * z A ^ (f + 1) + - Hh * z A ^ (f + 1 + 1)) *
        z (A + 1) ^ (f + 1) + - (- Hh * z A ^ (f + 1 + 1)) * z (A + 1) ^ (f + 1 + 1))
      ∈ Nul (A + 1 + 1) := by
  obtain ⟨i1, z1, i0⟩ := I
  have up : ∀ i, i + 1 < A → sg i (s A * s (A + 1) * z A ^ (f + 1) * z (A + 1) ^ f) =
      s A * s (A + 1) * z A ^ (f + 1) * z (A + 1) ^ f := fun i hi => by
    simp only [map_mul, sg_pow i A _ _ (by omega) (by omega),
      sg_pow i (A + 1) _ _ (by omega) (by omega), sg_ne (i := i) (j := A) _ (by omega) (by omega),
      sg_ne (i := i) (j := A + 1) _ (by omega) (by omega)]
  have i0' := Nul_mono (show A ≤ A + 1 + 1 by omega) (Nul_mul i0 _ up)
  have hN := Nn_mem (D := A + 1 + 1) (i := A) (by omega) (Hh * (z A ^ f * z (A + 1) ^ f)) (by
    simp only [map_mul, map_pow, h.lowH A le_rfl, sg_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring)
  rcases A with _ | B
  · have := h.Q0; subst this
    refine (congrArg (· ∈ Nul (0 + 1 + 1)) ?_).mpr (add_mem i0' hN)
    rw [Sp_succ, Sp_succ, W2]; ring
  · simp only [Nat.add_sub_cancel] at *
    have hB : B + 1 ≠ B := by omega
    have hC : B + 1 + 1 ≠ B := by omega
    have hN2 := Nn_mem (D := B + 1 + 1 + 1) (i := B + 1) (by omega)
      (Q * z B ^ (f + 2) * (z (B + 1) ^ f * z (B + 1 + 1) ^ f)) (by
        rw [map_mul, map_mul, h.lowQ (B + 1) (by omega), sg_pow _ B _ _ (by omega) (by omega)]
        simp only [map_mul, map_pow, sg_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
        ring)
    have half : ∀ i, sg i (MvPolynomial.C (1 / 2)) = MvPolynomial.C (1 / 2) :=
      fun i => (sg i).commutes _
    have hE1 := Nul_E (D := B + 1 + 1 + 1) (i := B) (by omega)
      (MvPolynomial.C (1 / 2) * Q * (z B ^ (f + 1) * z (B + 1) ^ (f + 1)) *
        (z (B + 1 + 1) ^ (f + 1) * (z (B + 1 + 1) - 1))) (by
        rw [map_mul, map_mul, map_mul, h.lowQ B le_rfl, half]
        simp only [map_mul, map_sub, map_one, map_pow, sg_X, Equiv.swap_apply_left,
          Equiv.swap_apply_right, sw_ne hC (show B + 1 + 1 ≠ B + 1 by omega)]
        ring)
    have hE2 := Nul_E (D := B + 1 + 1 + 1) (i := B + 1) (by omega)
      (MvPolynomial.C (1 / 2) * Q * (z B ^ (f + 1) * (z B - 1)) *
        (z (B + 1) ^ (f + 1) * z (B + 1 + 1) ^ (f + 1))) (by
        rw [map_mul, map_mul, map_mul, h.lowQ (B + 1) (by omega), half]
        simp only [map_mul, map_sub, map_one, map_pow, sg_X, Equiv.swap_apply_left,
          Equiv.swap_apply_right, sw_ne (show B ≠ B + 1 by omega) (show B ≠ B + 1 + 1 by omega)]
        ring)
    refine (congrArg (· ∈ Nul (B + 1 + 1 + 1)) ?_).mpr
      (add_mem (add_mem (add_mem (add_mem i0' hN) hN2) hE1) hE2)
    have h1 : (MvPolynomial.C (1 / 2) : P) * 2 = 1 := by
      rw [show (2 : P) = MvPolynomial.C 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num
    rw [Sp_succ, Sp_succ, W2, E, E]
    linear_combination (-1 : P) * (Q * z B ^ (f + 1) * z (B + 1) ^ (f + 1) *
      z (B + 1 + 1) ^ (f + 1) * (z B - z B * z (B + 1) + z B * z (B + 1) * z (B + 1 + 1) - 1)) * h1

end

end DW.IceP
