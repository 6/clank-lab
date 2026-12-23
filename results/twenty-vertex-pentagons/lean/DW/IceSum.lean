import DW.IceCol

/-! # The column recursion as a sum over edge configurations -/

namespace DW.IceP

/-- Number of departures. -/
def cnt {y : ℕ} (O : Fin y → Bool × Bool) : ℕ := ∑ i, sz (O i)

/-- The monomial of the departures. -/
noncomputable def Zd (H : ℕ) : (y : ℕ) → (Fin y → Bool × Bool) → P
  | 0, _ => 1
  | y + 1, O => Zd H y (Fin.init O) * mon (H - 1 - y) (cnt (Fin.init O)) (O (Fin.last y))

theorem cnt_succ {y : ℕ} (O : Fin (y + 1) → Bool × Bool) :
    cnt O = cnt (Fin.init O) + sz (O (Fin.last y)) := Fin.sum_univ_castSucc _

/-- Vertical edges `V` join the arrivals `a` to the departures `O`. -/
def Con (a : ℕ → ℕ) {y : ℕ} (V : Fin (y + 1) → Bool) (O : Fin y → Bool × Bool) : Prop :=
  V 0 = false ∧ ∀ i : Fin y, a i + (V i.castSucc).toNat = sz (O i) + (V i.succ).toNat

instance (a : ℕ → ℕ) {y : ℕ} (V : Fin (y + 1) → Bool) (O : Fin y → Bool × Bool) :
    Decidable (Con a V O) := by unfold Con; infer_instance

theorem Con_succ (a : ℕ → ℕ) {y : ℕ} (V : Fin (y + 1 + 1) → Bool) (O : Fin (y + 1) → Bool × Bool) :
    Con a V O ↔ Con a (Fin.init V) (Fin.init O) ∧
      a y + (V (Fin.last y).castSucc).toNat = sz (O (Fin.last y)) + (V (Fin.last _)).toNat := by
  unfold Con
  rw [Fin.forall_fin_succ', and_assoc]
  rfl

theorem Con.cnt_eq {a : ℕ → ℕ} {y : ℕ} {V : Fin (y + 1) → Bool} {O : Fin y → Bool × Bool}
    (h : Con a V O) : cnt O + (V (Fin.last y)).toNat = Ar a y := by
  induction y with
  | zero =>
    have : V (Fin.last 0) = false := h.1
    rw [this]; simp [cnt, Ar]
  | succ y ih =>
    obtain ⟨h1, h2⟩ := (Con_succ a V O).1 h
    have h3 := ih h1
    rw [cnt_succ, Ar_succ, ← h3]
    have : (Fin.init V : Fin (y + 1) → Bool) (Fin.last y) = V (Fin.last y).castSucc := rfl
    rw [this]; omega

theorem sum_snoc {y : ℕ} {α M : Type*} [Fintype α] [AddCommMonoid M] (g : (Fin (y + 1) → α) → M) :
    ∑ O, g O = ∑ o : α, ∑ O' : Fin y → α, g (Fin.snoc O' o) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (y + 1) => α) _ _ fun _ => rfl).symm

theorem Pr_eq (H : ℕ) (a : ℕ → ℕ) (y : ℕ) (v : Bool) : Pr H a y v =
    ∑ O : Fin y → Bool × Bool, ∑ V : Fin (y + 1) → Bool,
      if Con a V O ∧ V (Fin.last y) = v then Zd H y O else 0 := by
  induction y generalizing v with
  | zero =>
    rw [Fintype.sum_unique, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    cases v <;> simp [Pr, Con, Zd]
  | succ y ih =>
    have key : ∀ (o : Bool × Bool) (w : Bool) (O : Fin y → Bool × Bool) (V : Fin (y + 1) → Bool),
        (if Con a (Fin.snoc V w : Fin (y + 1 + 1) → Bool) (Fin.snoc O o : Fin (y + 1) → _) ∧
          (Fin.snoc V w : Fin (y + 1 + 1) → Bool) (Fin.last (y + 1)) = v then
          Zd H (y + 1) (Fin.snoc O o) else 0) =
        if w = v then (∑ u : Bool, if a y + u.toNat = sz o + v.toNat then
          (if Con a V O ∧ V (Fin.last y) = u then Zd H y O else 0) *
            mon (H - 1 - y) (Ar a y - u.toNat) o else 0) else 0 := by
      intro o w O V
      simp only [Con_succ, Zd, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]
      by_cases hw : w = v
      · subst hw
        by_cases hC : Con a V O
        · have hc := hC.cnt_eq
          rw [Finset.sum_eq_single (V (Fin.last y)) (fun u _ hu => by
            simp [Ne.symm hu]) (by simp), show cnt O = Ar a y - (V (Fin.last y)).toNat by omega]
          simp [hC]
        · simp [hC]
      · simp [hw]
    rw [sum_snoc]
    simp only [sum_snoc (y := y + 1), key]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [Pr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [ih, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun O _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hc : a y + u.toNat = sz o + v.toNat
    · simp only [hc, ite_true]
    · simp only [hc, ite_false, Finset.sum_const_zero]

/-! ### Grouping the arrivals of the next column by row -/

/-- East edges entering row `y`. -/
def hh {H : ℕ} (O : Fin H → Bool × Bool) (y : ℕ) : ℕ := if h : y < H then (O ⟨y, h⟩).1.toNat else 0
/-- Southeast edges arriving at row `y`. -/
def dd {H : ℕ} (O : Fin H → Bool × Bool) : ℕ → ℕ
  | 0 => 0
  | y + 1 => if h : y < H then (O ⟨y, h⟩).2.toNat else 0
def ar {H : ℕ} (O : Fin H → Bool × Bool) (y : ℕ) : ℕ := hh O y + dd O y

theorem dd_le {H : ℕ} (O : Fin H → Bool × Bool) (y : ℕ) : dd O y ≤ 1 := by
  rcases y with _ | y
  · simp [dd]
  · rw [dd]; split_ifs <;> simp [Bool.toNat_le]

theorem ar_le {H : ℕ} (O : Fin H → Bool × Bool) (y : ℕ) : ar O y ≤ 2 := by
  have h1 : hh O y ≤ 1 := by unfold hh; split_ifs <;> simp [Bool.toNat_le]
  have h2 := dd_le O y
  unfold ar; omega

theorem regroup {H : ℕ} (O : Fin H → Bool × Bool) (y : ℕ) (hy : y ≤ H) :
    cnt (fun i : Fin y => O (Fin.castLE hy i)) = Ar (ar O) y + dd O y ∧
    Zd H y (fun i : Fin y => O (Fin.castLE hy i)) =
      Zar H (ar O) y * z (Ar (ar O) y) ^ ((H - y) * dd O y) := by
  induction y with
  | zero => simp [cnt, Ar, Zd, Zar, dd]
  | succ y ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e : (Fin.init fun i : Fin (y + 1) => O (Fin.castLE hy i)) =
      fun i : Fin y => O (Fin.castLE (by omega) i) := rfl
    have e2 : O (Fin.castLE hy (Fin.last y)) = O ⟨y, by omega⟩ := rfl
    have a1 : ar O y = (O ⟨y, by omega⟩).1.toNat + dd O y := by
      rw [ar, hh, dite_eq_left (show y < H by omega)]
    have a2 : dd O (y + 1) = (O ⟨y, by omega⟩).2.toNat := by
      rw [dd, dite_eq_left (show y < H by omega)]
    obtain ⟨f, hf⟩ : ∃ f, H - y = f + 1 := ⟨H - y - 1, by omega⟩
    have hf1 : H - 1 - y = f := by omega
    have hf2 : H - (y + 1) = f := by omega
    refine ⟨?_, ?_⟩
    · rw [cnt_succ, e, h1, e2, Ar_succ, a1, a2, sz]; omega
    · rw [Zd, e, h2, h1, e2, Zar_succ, Ar_succ, a1, a2, hf, hf1, hf2, mon]
      have h3 : dd O y = 0 ∨ dd O y = 1 := by
        have := dd_le O y
        omega
      rcases h3 with h3 | h3 <;> rw [h3] <;> rcases O ⟨y, by omega⟩ with ⟨_ | _, _ | _⟩ <;>
        simp [Finset.prod_range_succ, add_assoc] <;> ring

end DW.IceP
