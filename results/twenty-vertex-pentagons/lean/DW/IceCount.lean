import DW.IceSum

/-! # Counting column by column -/

open PowerSeries

namespace DW.IceP

abbrev S (H : ℕ) := Fin H → Bool × Bool
abbrev VV (H : ℕ) := Fin (H + 1) → Bool

def zS (H : ℕ) : S H := fun _ => (false, false)

/-- A column takes the east and southeast edges `O` to `O'` through the vertical edges `V`. -/
def Col {H : ℕ} (O O' : S H) (V : VV H) : Prop :=
  (∀ y : Fin H, y.val + 1 = H → (O y).2 = false) ∧ Con (ar O) V O' ∧ V (Fin.last H) = true

instance {H : ℕ} (O O' : S H) (V : VV H) : Decidable (Col O O' V) := by
  unfold Col; infer_instance

/-- A chain of columns from `O` to the empty state. -/
def Chain {H r : ℕ} (O : S H) (f : Fin (r + 1) → S H) (g : Fin r → VV H) : Prop :=
  f 0 = O ∧ f (Fin.last r) = zS H ∧ ∀ i : Fin r, Col (f i.castSucc) (f i.succ) (g i)

instance {H r : ℕ} (O : S H) (f : Fin (r + 1) → S H) (g : Fin r → VV H) :
    Decidable (Chain O f g) := by unfold Chain; infer_instance

def N {H : ℕ} (r : ℕ) (O : S H) : ℚ :=
  ∑ f : Fin (r + 1) → S H, ∑ g : Fin r → VV H, if Chain O f g then 1 else 0

theorem sum_cons {y : ℕ} {α M : Type*} [Fintype α] [AddCommMonoid M] (g : (Fin (y + 1) → α) → M) :
    ∑ O, g O = ∑ o : α, ∑ O' : Fin y → α, g (Fin.cons o O') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (y + 1) => α) _ _ fun _ => rfl).symm

theorem N_zero {H : ℕ} (O : S H) : N 0 O = if O = zS H then 1 else 0 := by
  rw [N, sum_cons]
  simp only [Fintype.sum_unique, Chain, IsEmpty.forall_iff, and_true]
  rw [Finset.sum_eq_single O]
  · simp [Fin.last]
  · intro b _ hb; simp [hb]
  · simp

theorem Chain_cons {H r : ℕ} (O O0 : S H) (f : Fin (r + 1) → S H) (V : VV H) (g : Fin r → VV H) :
    Chain O (Fin.cons O0 f : Fin (r + 1 + 1) → S H) (Fin.cons V g : Fin (r + 1) → VV H) ↔
      O0 = O ∧ Col O0 (f 0) V ∧ Chain (f 0) f g := by
  unfold Chain
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ, ← Fin.succ_last,
    ← Fin.succ_castSucc, true_and]
  tauto

theorem N_succ {H : ℕ} (r : ℕ) (O : S H) :
    N (r + 1) O = ∑ O' : S H, ∑ V : VV H, if Col O O' V then N r O' else 0 := by
  have h1 : N (r + 1) O = ∑ f : Fin (r + 1) → S H, ∑ V : VV H, ∑ g : Fin r → VV H,
      if Col O (f 0) V ∧ Chain (f 0) f g then 1 else 0 := by
    rw [N, sum_cons, Finset.sum_eq_single O]
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [sum_cons]
      simp only [Chain_cons, true_and]
    · intro b _ hb
      refine Finset.sum_eq_zero fun f _ => ?_
      rw [sum_cons]
      simp only [Chain_cons, hb, false_and, ite_false, Finset.sum_const_zero]
    · simp
  have h2 : ∀ O' : S H, (∑ V : VV H, if Col O O' V then N r O' else 0) =
      ∑ f : Fin (r + 1) → S H, ∑ V : VV H, ∑ g : Fin r → VV H,
        if Col O O' V ∧ Chain O' f g then 1 else 0 := by
    intro O'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    by_cases h : Col O O' V <;> simp [h, N]
  rw [h1, Finset.sum_congr rfl fun O' _ => h2 O']
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single (f 0)]
  · intro b _ hb
    have : ∀ g, ¬ Chain b f g := fun g hg => hb hg.1.symm
    simp [this]
  · simp

theorem ps_Zar (H : ℕ) (a : ℕ → ℕ) (r y : ℕ) (h : Ar a y ≤ r) :
    ps r (Zar H a y) = Zar H a y := by
  induction y with
  | zero => simp [Zar]
  | succ y ih =>
    rw [Ar_succ] at h
    rw [Zar_succ, map_mul, ih (by omega), map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [map_pow, ps_X_ne (Or.inl (by omega))]

theorem cnt_zero {H : ℕ} {O : S H} (h : cnt O = 0) : O = zS H := by
  funext y
  have := (Finset.sum_eq_zero_iff.1 h) y (Finset.mem_univ _)
  rcases hO : O y with ⟨_ | _, _ | _⟩ <;> simp [sz, hO, zS] at this ⊢

theorem Zd_zero (H y : ℕ) : Zd H y (fun _ => (false, false)) = 1 := by
  induction y with
  | zero => rfl
  | succ y ih =>
    rw [Zd, show (Fin.init fun _ : Fin (y + 1) => (false, false)) = fun _ => (false, false) from rfl,
      ih]
    simp [mon]

/-- Formula (1): the number of completions as a value of the functional. -/
theorem N_eq {F : ℕ → ℚ⟦X⟧} (hF : Mom F) {H : ℕ} (r : ℕ) (O : S H) (h : cnt O = r) :
    N r O = Lam F 0 r (Zd H H O * Kp r) := by
  induction r generalizing O with
  | zero =>
    have hO := cnt_zero h
    rw [N_zero, hO, ite_eq_left rfl, show Zd H H (zS H) = 1 from Zd_zero H H]
    have := Lam_prod (F := F) 0 0 (fun _ => 0) (fun _ => 0)
    simp only [Finset.range_zero, Finset.prod_empty, Matrix.det_isEmpty] at this
    simp [Kp, this]
  | succ r ih =>
    obtain ⟨g1, g2⟩ := regroup O H le_rfl
    have g3 : (fun i : Fin H => O (Fin.castLE le_rfl i)) = O := rfl
    rw [g3] at g1 g2
    rw [Nat.sub_self, zero_mul, pow_zero, mul_one] at g2
    rw [N_succ, g2]
    by_cases hov : ∀ y : Fin H, y.val + 1 = H → (O y).2 = false
    · have hd : dd O H = 0 := by
        rcases H with _ | H
        · rfl
        · rw [dd, dite_eq_left (Nat.lt_succ_self H), hov _ rfl]; rfl
      have hA : Ar (ar O) H = r + 1 := by omega
      rw [← Lam_col hF H (ar O) (ar_le O) r hA, Pr_eq, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun O' _ => ?_
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun V _ => ?_
      by_cases hC : Con (ar O) V O' ∧ V (Fin.last H) = true
      · have hc := hC.1.cnt_eq
        rw [hC.2, hA] at hc
        rw [ite_eq_left (show Col O O' V from ⟨hov, hC⟩), ite_eq_left hC,
          ih O' (by simpa using hc)]
      · rw [ite_eq_right (show ¬ Col O O' V from fun h => hC h.2), ite_eq_right hC, zero_mul,
          map_zero]
    · have hd : dd O H ≠ 0 := by
        push Not at hov
        obtain ⟨y, hy, hy2⟩ := hov
        rcases H with _ | H
        · exact y.elim0
        · have : y = ⟨H, Nat.lt_succ_self H⟩ := Fin.ext (by simpa using hy)
          rw [dd, dite_eq_left (Nat.lt_succ_self H), ← this]
          simpa using hy2
      have hd' := dd_le O H
      have e : ps r (Zar H (ar O) H * Kp (r + 1)) = Zar H (ar O) H * Kp (r + 1) := by
        rw [map_mul, ps_Zar _ _ _ _ (by omega), ps_Kp]
      rw [← e, Lam_ps hF _ _ _ (Nat.lt_succ_self r)]
      refine Finset.sum_eq_zero fun O' _ => Finset.sum_eq_zero fun V _ => ?_
      rw [ite_eq_right (fun h => hov h.1)]

end DW.IceP
