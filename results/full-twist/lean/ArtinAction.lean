/- The Artin swaps act on the free group. We need no faithfulness assertion. -/
import Rows
namespace Spokes
noncomputable section

def swap (i : ℕ) : MulAut F := MulEquiv.ofBijective (S i) ⟨by
  intro x y h
  have eq : T i (i+1) x = T i (i+1) y := by rw [S_sq, S_sq, h]
  simpa only [BT (Nat.lt_succ_self i)] using congrArg (B i (i+1)) eq, S_onto i⟩

theorem swap_apply (i : ℕ) (x : F) : swap i x = S i x := rfl

theorem aut_ext {a b : MulAut F} (h : ∀ i, a (X i) = b (X i)) : a = b := by
  have eq : a.toMonoidHom = b.toMonoidHom := FreeGroup.ext_hom _ _ h
  exact MulEquiv.ext fun x => DFunLike.congr_fun eq x

theorem art_swap (n : ℕ) : Art n swap where
  far := by
    intro i j _ h _
    apply aut_ext
    intro k
    simp only [MulAut.mul_apply, swap_apply]
    have a : i ≠ j := by omega
    have b : i+1 ≠ j := by omega
    have d : i ≠ j+1 := by omega
    by_cases k1 : k = i ∨ k = i+1 ∨ k = j ∨ k = j+1
    · rcases k1 with p|p|p|p <;> subst k <;>
        simp [S_X, a, b, d, a.symm, b.symm, d.symm]
    · push Not at k1
      simp [S_X, k1]
  near := by
    intro i _ _
    apply aut_ext
    intro k
    simp only [MulAut.mul_apply, swap_apply]
    by_cases k1 : k = i ∨ k = i+1 ∨ k = i+2
    · rcases k1 with p|p|p <;> subst k <;> simp [S_X, mul_assoc, show i+1+1 ≠ i by omega, show i ≠ i+1+1 by omega]
    · push Not at k1
      simp [S_X, k1]

theorem swap_A {i j} (h : i < j) (u : F) : A swap i j u = T i j u := by
  induction j, h using Nat.le_induction generalizing u with
  | base => rw [A_next, MulAut.mul_apply, swap_apply, swap_apply, S_sq]
  | succ j hj ih =>
    obtain ⟨v,rfl⟩ := (swap j).surjective u
    rw [A_step _ (show i < j from hj), MulAut.mul_apply, MulAut.mul_apply,
      MulAut.inv_apply_self, ih, swap_apply, swap_apply, S_conj (show i < j from hj)]

theorem swap_product {s : Events} (h : Ordered s) (u : F) :
    val swap (product s) u = go s u := by
  induction s generalizing u with
  | nil => rw [product_nil]; rfl
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    have ij : i < j := h (i,j) (by simp)
    rw [product_cons, MulAut.mul_apply, swap_A ij, go_cons]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _

theorem D_on (m : ℕ) : On (InRange m) (D m) := by
  induction m with
  | zero => exact .one
  | succ m ih =>
    rw [D_succ]
    refine .mul (.gen ⟨by omega,le_rfl⟩) ?_
    exact ih.image (MonoidHom.id F) fun i hi => .gen ⟨hi.1,Nat.le.step hi.2⟩

theorem S_below {i m : ℕ} (h : m < i) : S i (D m) = D m := by
  apply (D_on _).fixed
  intro j hj
  have z := hj.2
  simp [S_X, show j ≠ i by omega, show j ≠ i+1 by omega]

theorem S_D {m i : ℕ} (hi : 1 ≤ i) (hm : i < m) : S i (D m) = D m := by
  induction m, hm using Nat.le_induction with
  | base =>
    cases i with
    | zero => omega
    | succ k => simp [D_succ, map_mul, S_X, S_below (Nat.lt_succ_self k), mul_assoc]
  | succ m h ih =>
    rw [D_succ, map_mul, ih]
    simp [S_X, show m+1 ≠ i by omega, show m ≠ i by omega]

theorem T_D {m i j : ℕ} (hi : 1 ≤ i) (h : i < j) (hj : j ≤ m) : T i j (D m) = D m := by
  induction j, h using Nat.le_induction with
  | base => rw [S_sq, S_D hi hj, S_D hi hj]
  | succ j ij ih =>
    have d := S_D (by omega : 1 ≤ j) (by omega : j < m)
    have a := S_conj (show i < j from ij) (D m)
    rw [d, ih (by omega), d] at a
    exact a

theorem go_D {m s} (h : Labels m s) : go s (D m) = D m := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    have h' : 1 ≤ i ∧ i < j ∧ j ≤ m := h (i,j) (by simp)
    rw [go_cons, T_D h'.1 h'.2.1 h'.2.2, ih h.cons.2.2]

theorem back_go {s} (h : Ordered s) (u : F) : back s (go s u) = u := by
  induction s generalizing u with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    have ij : i < j := h (i,j) (by simp)
    rw [go_cons, back_cons, ih (fun e he => h e (List.mem_cons_of_mem _ he)), BT ij]

theorem back_D {m s} (h : Labels m s) : back s (D m) = D m := by
  simpa only [go_D h] using back_go h.ord (D m)

end
end Spokes
