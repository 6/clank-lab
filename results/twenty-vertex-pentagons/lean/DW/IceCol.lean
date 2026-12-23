import DW.IceRow

/-! # The column recursion and its value under the functional -/

open PowerSeries

namespace DW.IceP

/-- Number of arrivals above row `y`. -/
def Ar (a : ℕ → ℕ) (y : ℕ) : ℕ := ∑ i ∈ Finset.range y, a i

theorem Ar_succ (a : ℕ → ℕ) (y : ℕ) : Ar a (y + 1) = Ar a y + a y := Finset.sum_range_succ _ _

/-- The monomial of the arrivals. -/
noncomputable def Zar (H : ℕ) (a : ℕ → ℕ) (y : ℕ) : P :=
  ∏ i ∈ Finset.range y, ∏ j ∈ Finset.range (a i), z (Ar a i + j) ^ (H - i)

theorem Zar_succ (H : ℕ) (a : ℕ → ℕ) (y : ℕ) : Zar H a (y + 1) =
    Zar H a y * ∏ j ∈ Finset.range (a y), z (Ar a y + j) ^ (H - y) := Finset.prod_range_succ _ _

/-- Occupied edges of a pair. -/
def sz (o : Bool × Bool) : ℕ := o.1.toNat + o.2.toNat

/-- Weight of the departures `o` at a row of deficit `f`, from slot `D` on. -/
noncomputable def mon (f D : ℕ) (o : Bool × Bool) : P :=
  (if o.1 then z D ^ (f + 1) else 1) * (if o.2 then z (D + o.1.toNat) ^ f else 1)

/-- Sum over the first `y` rows of a column, with vertical edge `v` below. -/
noncomputable def Pr (H : ℕ) (a : ℕ → ℕ) : ℕ → Bool → P
  | 0, v => if v then 0 else 1
  | y + 1, v' => ∑ v : Bool, ∑ o : Bool × Bool,
      if a y + v.toNat = sz o + v'.toNat then
        Pr H a y v * mon (H - 1 - y) (Ar a y - v.toNat) o else 0

theorem Pr_inv (H : ℕ) (a : ℕ → ℕ) (ha : ∀ y, a y ≤ 2) (y : ℕ) (hy : y ≤ H) :
    ∃ Q Hh, St (Ar a y) (Zar H a y) Q Hh ∧
      Inv (Ar a y) (H - y) (Pr H a y true) (Pr H a y false) Q Hh := by
  induction y with
  | zero =>
    refine ⟨0, 1, by simpa [Ar, Zar] using St.init, ⟨?_, ?_, ?_⟩⟩ <;> simp [Pr, Ar, Sp]
  | succ y ih =>
    obtain ⟨Q, Hh, hS, hI⟩ := ih (by omega)
    obtain ⟨f, hf⟩ : ∃ f, H - y = f + 1 := ⟨H - y - 1, by omega⟩
    have hf1 : H - 1 - y = f := by omega
    have hf2 : H - (y + 1) = f := by omega
    rw [hf] at hI
    have cY := claimY hS hI
    have cX := claimX hS hI
    have cV := claimV hS hI
    have hS1 := hS.step (Nat.succ_ne_zero f)
    have hS2 := hS1.step (Nat.succ_ne_zero f)
    rw [Ar_succ, Zar_succ, hf, hf2]
    have h2 := ha y
    have hz := hI.z1
    obtain h | h | h : a y = 0 ∨ a y = 1 ∨ a y = 2 := by omega
    · have p1 : Pr H a (y + 1) true = Pr H a y true := by
        simp [Pr, hf1, Fintype.sum_prod_type, sz, h, mon]
      have p0 : Pr H a (y + 1) false = Pr H a y false + Pr H a y true * W1 f (Ar a y - 1) := by
        simp [Pr, hf1, Fintype.sum_prod_type, sz, h, mon, W1]; ring
      rw [p1, p0, h]
      exact ⟨Q, Hh, by simpa using hS, ⟨hI.i1, hz, cY⟩⟩
    · have p1 : Pr H a (y + 1) true = Pr H a y false + Pr H a y true * W1 f (Ar a y - 1) := by
        simp [Pr, hf1, Fintype.sum_prod_type, sz, h, mon, W1]; ring
      have p0 : Pr H a (y + 1) false =
          Pr H a y false * W1 f (Ar a y) + Pr H a y true * W2 f (Ar a y - 1) := by
        simp [Pr, hf1, Fintype.sum_prod_type, sz, h, mon, W1, W2]; ring
      rw [p1, p0, h]
      exact ⟨_, _, by simpa using hS1, ⟨cY, by omega, cX⟩⟩
    · have p1 : Pr H a (y + 1) true =
          Pr H a y false * W1 f (Ar a y) + Pr H a y true * W2 f (Ar a y - 1) := by
        simp [Pr, hf1, Fintype.sum_prod_type, sz, h, mon, W1, W2]; ring
      have p0 : Pr H a (y + 1) false = Pr H a y false * W2 f (Ar a y) := by
        simp [Pr, hf1, Fintype.sum_prod_type, sz, h, mon, W2]
      rw [p1, p0, h]
      exact ⟨_, _, by simpa [Finset.prod_range_succ, mul_assoc] using hS2, ⟨cX, by omega, cV⟩⟩

/-- Formula (1), the induction step. -/
theorem Lam_col {F : ℕ → ℚ⟦X⟧} (hF : Mom F) (H : ℕ) (a : ℕ → ℕ) (ha : ∀ y, a y ≤ 2) (r : ℕ)
    (hr : Ar a H = r + 1) :
    Lam F 0 r (Pr H a H true * Kp r) = Lam F 0 (r + 1) (Zar H a H * Kp (r + 1)) := by
  obtain ⟨Q, Hh, hS, hI⟩ := Pr_inv H a ha H le_rfl
  rw [hr] at hS hI
  have h1 := Lam_Nul hF 1 r hI.i1
  rw [Nat.add_sub_cancel, sub_mul, map_sub, sub_eq_zero] at h1
  rw [Lam_shift, show Pr H a H true * Kp r * ∏ j ∈ Finset.range r, s j =
    Pr H a H true * Sp r * Kp r by rw [Sp]; ring, h1, Lam_expand hF, hS.hQ, T, Finset.sum_mul,
    map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [map_mul (ps i), hS.div i hi', zero_mul, map_zero, map_zero, sub_zero, map_mul (ph i),
    ph_Kp i r (by omega)]
  have e : (-1 : P) ^ i = MvPolynomial.C ((-1 : ℚ) ^ i) := by simp
  rw [e, mul_assoc, mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  congr 2
  ring

end DW.IceP
