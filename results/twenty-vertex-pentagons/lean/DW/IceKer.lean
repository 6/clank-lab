import DW.IceLam2

/-! # The kernel, its symmetry and the null space -/

open PowerSeries

namespace DW.IceP

variable {F : ℕ → ℚ⟦X⟧}

noncomputable def K (i j : ℕ) : P := z i + (1 - s i - z i) * s j
noncomputable def E (i j : ℕ) : P := 1 - z i + z j + z i * z j
noncomputable def Kc (j : ℕ) : P := ∏ i ∈ Finset.range j, K i j
noncomputable def Kp (n : ℕ) : P := ∏ j ∈ Finset.range n, Kc j

theorem Kp_succ (n : ℕ) : Kp (n + 1) = Kp n * Kc n := Finset.prod_range_succ _ _

theorem sg_X (i j : ℕ) (b : Bool) :
    sg i (MvPolynomial.X (j, b)) = MvPolynomial.X (Equiv.swap i (i + 1) j, b) := by
  simp [sg]

theorem sg_K (i a b : ℕ) :
    sg i (K a b) = K (Equiv.swap i (i + 1) a) (Equiv.swap i (i + 1) b) := by
  simp [K, sg_X]

theorem sw_ne {i j : ℕ} (h : j ≠ i) (h' : j ≠ i + 1) : Equiv.swap i (i + 1) j = j :=
  Equiv.swap_apply_of_ne_of_ne h h'

theorem Kp_split (i n : ℕ) (h : i + 2 ≤ n) : ∃ R, Kp n = K i (i + 1) * R ∧ sg i R = R := by
  induction n, h using Nat.le_induction with
  | base =>
    refine ⟨Kp i * (Kc i * ∏ a ∈ Finset.range i, K a (i + 1)), ?_, ?_⟩
    · rw [Kp_succ, Kp_succ, Kc, Kc, Finset.prod_range_succ (n := i)]; ring
    · have h1 : sg i (Kp i) = Kp i := by
        simp only [Kp, Kc, map_prod]
        refine Finset.prod_congr rfl fun b hb => Finset.prod_congr rfl fun a ha => ?_
        have := Finset.mem_range.1 hb
        have := Finset.mem_range.1 ha
        rw [sg_K, sw_ne (by omega) (by omega), sw_ne (by omega) (by omega)]
      have h2 : sg i (Kc i) = ∏ a ∈ Finset.range i, K a (i + 1) := by
        simp only [Kc, map_prod]
        refine Finset.prod_congr rfl fun a ha => ?_
        have := Finset.mem_range.1 ha
        rw [sg_K, sw_ne (by omega) (by omega), Equiv.swap_apply_left]
      have h3 : sg i (∏ a ∈ Finset.range i, K a (i + 1)) = Kc i := by
        simp only [Kc, map_prod]
        refine Finset.prod_congr rfl fun a ha => ?_
        have := Finset.mem_range.1 ha
        rw [sg_K, sw_ne (by omega) (by omega), Equiv.swap_apply_right]
      rw [map_mul, map_mul, h1, h2, h3]; ring
  | succ n hn ih =>
    obtain ⟨R, h1, h2⟩ := ih
    refine ⟨R * Kc n, by rw [Kp_succ, h1, mul_assoc], ?_⟩
    rw [map_mul, h2]
    congr 1
    simp only [Kc, map_prod]
    refine Finset.prod_nbij' (Equiv.swap i (i + 1)) (Equiv.swap i (i + 1)) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      have := Finset.mem_range.1 ha
      rw [Finset.mem_range, Equiv.swap_apply_def]; split_ifs <;> omega
    · intro a ha
      have := Finset.mem_range.1 ha
      rw [Finset.mem_range, Equiv.swap_apply_def]; split_ifs <;> omega
    · intro a _; simp
    · intro a _; simp
    · intro a _
      rw [sg_K, sw_ne (j := n) (by omega) (by omega)]

theorem Lam_E (hF : Mom F) (c n i : ℕ) (hi : i + 1 < n) (q : P) (hq : sg i q = q) :
    Lam F c n (q * E i (i + 1) * Kp n) = 0 := by
  obtain ⟨R, h1, h2⟩ := Kp_split i n hi
  have h3 := Lam_swap (F := F) c n i hi (q * E i (i + 1) * Kp n)
  have h4 : sg i (q * E i (i + 1) * Kp n) = q * E i (i + 1) * Kp n +
      (q * R * (1 - s (i + 1)) * (1 - z (i + 1))) * rel i +
      (q * R * (1 - s i) * (1 - z i) * -1) * rel (i + 1) := by
    rw [h1, map_mul, map_mul, map_mul, h2, hq, sg_K]
    simp only [E, K, rel, map_add, map_sub, map_mul, map_one, sg_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring
  rw [h4, map_add, map_add, Lam_rel hF _ _ _ (by omega), Lam_rel hF _ _ _ hi] at h3
  linarith

/-- The null space on the first `D` slots. -/
noncomputable def Nul (D : ℕ) : Submodule ℚ P := Submodule.span ℚ
  ({p | ∃ i, i < D ∧ ∃ q, p = q * rel i} ∪
   {p | ∃ i, i + 1 < D ∧ ∃ q, sg i q = q ∧ p = q * E i (i + 1)})

theorem Nul_rel {D i : ℕ} (h : i < D) (q : P) : q * rel i ∈ Nul D :=
  Submodule.subset_span (Or.inl ⟨i, h, q, rfl⟩)

theorem Nul_E {D i : ℕ} (h : i + 1 < D) (q : P) (hq : sg i q = q) : q * E i (i + 1) ∈ Nul D :=
  Submodule.subset_span (Or.inr ⟨i, h, q, hq, rfl⟩)

theorem Nul_mono {D D' : ℕ} (h : D ≤ D') : Nul D ≤ Nul D' := by
  refine Submodule.span_mono ?_
  rintro p (⟨i, hi, q, rfl⟩ | ⟨i, hi, q, hq, rfl⟩)
  · exact Or.inl ⟨i, by omega, q, rfl⟩
  · exact Or.inr ⟨i, by omega, q, hq, rfl⟩

theorem Nul_mul {D : ℕ} {p : P} (hp : p ∈ Nul D) (u : P) (hu : ∀ i, i + 1 < D → sg i u = u) :
    p * u ∈ Nul D := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨i, hi, q, rfl⟩ | ⟨i, hi, q, hq, rfl⟩
    · rw [show q * rel i * u = (q * u) * rel i by ring]; exact Nul_rel hi _
    · rw [show q * E i (i + 1) * u = (q * u) * E i (i + 1) by ring]
      exact Nul_E hi _ (by rw [map_mul, hq, hu i hi])
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem Lam_Nul (hF : Mom F) (c n : ℕ) {p : P} (hp : p ∈ Nul n) : Lam F c n (p * Kp n) = 0 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨i, hi, q, rfl⟩ | ⟨i, hi, q, hq, rfl⟩
    · rw [show q * rel i * Kp n = (q * Kp n) * rel i by ring]; exact Lam_rel hF _ _ _ hi _
    · exact Lam_E hF _ _ _ hi _ hq
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]

/-! ### Setting one slot to `s = 0`, `z = 1` -/

theorem ph_X_lt {i j : ℕ} (h : j < i) (b : Bool) :
    ph i (MvPolynomial.X (j, b)) = MvPolynomial.X (j, b) := by simp [ph, h]

theorem ph_X_gt {i j : ℕ} (h : i ≤ j) (b : Bool) :
    ph i (MvPolynomial.X (j + 1, b)) = MvPolynomial.X (j, b) := by
  simp [ph, show ¬ j + 1 < i by omega, show ¬ j + 1 = i by omega]

theorem ph_z (i : ℕ) : ph i (z i) = 1 := by simp [ph]
theorem ph_s (i : ℕ) : ph i (s i) = 0 := by simp [ph]

theorem ph_Kc_lt {i j : ℕ} (h : j < i) : ph i (Kc j) = Kc j := by
  simp only [Kc, map_prod]
  refine Finset.prod_congr rfl fun a ha => ?_
  have := Finset.mem_range.1 ha
  simp only [K, map_add, map_sub, map_mul, map_one, ph_X_lt h, ph_X_lt (show a < i by omega)]

theorem ph_Kc_self (i : ℕ) : ph i (Kc i) = ∏ a ∈ Finset.range i, z a := by
  simp only [Kc, map_prod]
  refine Finset.prod_congr rfl fun a ha => ?_
  have := Finset.mem_range.1 ha
  simp only [K, map_add, map_sub, map_mul, map_one, ph_s, ph_X_lt this]
  ring

theorem ph_Kc_gt {i j : ℕ} (h : i ≤ j) : ph i (Kc (j + 1)) = Kc j := by
  have key : ∀ l, i ≤ l → ph i (∏ a ∈ Finset.range (l + 1), K a (j + 1)) =
      ∏ a ∈ Finset.range l, K a j := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base =>
      rw [Finset.prod_range_succ, map_mul, map_prod]
      have : ph i (K i (j + 1)) = 1 := by
        simp only [K, map_add, map_sub, map_mul, map_one, ph_s, ph_z]; ring
      rw [this, mul_one]
      refine Finset.prod_congr rfl fun a ha => ?_
      simp only [K, map_add, map_sub, map_mul, map_one, ph_X_gt h,
        ph_X_lt (Finset.mem_range.1 ha)]
    | succ l hl ih =>
      rw [Finset.prod_range_succ, map_mul, ih, Finset.prod_range_succ (n := l)]
      simp only [K, map_add, map_sub, map_mul, map_one, ph_X_gt h, ph_X_gt hl]
  exact key j h

theorem ph_Kp (i n : ℕ) (h : i ≤ n) :
    ph i (Kp (n + 1)) = (∏ a ∈ Finset.range i, z a) * Kp n := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [Kp_succ, map_mul, ph_Kc_self, mul_comm]
    congr 1
    simp only [Kp, map_prod]
    exact Finset.prod_congr rfl fun a ha => ph_Kc_lt (Finset.mem_range.1 ha)
  | succ n hn ih => rw [Kp_succ, map_mul, ih, ph_Kc_gt hn, Kp_succ, mul_assoc]

/-! ### The last slot -/

theorem ps_X_ne {n j : ℕ} {b : Bool} (h : j ≠ n ∨ b = false) :
    ps n (MvPolynomial.X (j, b)) = MvPolynomial.X (j, b) := by
  have : ¬ ((j, b) = (n, true)) := by rintro ⟨⟩; simp at h
  simp [ps, this]

theorem ps_z (n : ℕ) : ps n (z n) = 0 := by simp [ps]

theorem ps_Kp (n : ℕ) : ps n (Kp (n + 1)) = Kp (n + 1) := by
  simp only [Kp, Kc, map_prod]
  refine Finset.prod_congr rfl fun b hb => Finset.prod_congr rfl fun a ha => ?_
  have := Finset.mem_range.1 hb
  have := Finset.mem_range.1 ha
  have h : a ≠ n := by omega
  simp only [K, map_add, map_sub, map_mul, map_one, ps_X_ne (Or.inl h), ps_X_ne (Or.inr rfl)]

end DW.IceP
