import GreedyRanks
import ClassSum

namespace Width.Star
open GreedyRanks Finset
noncomputable section
variable {m n : ℕ} (ξ : Fin m → List ℂ)

abbrev V := Option (Σ i, Fin ((ξ i).length - 1))
def E : V ξ → V ξ → Prop
  | none, none => False
  | none, some ⟨_,j⟩ | some ⟨_,j⟩, none => j.val = 0
  | some ⟨i,j⟩, some ⟨l,k⟩ => i = l ∧ (j.val + 1 = k.val ∨ k.val + 1 = j.val)

open scoped Classical

theorem symm (x y : V ξ) : E ξ x y → E ξ y x := by
  rcases x with _|⟨i,j⟩ <;> rcases y with _|⟨l,k⟩ <;> simp [E, or_comm, eq_comm]

variable (A : Fin m → Challenge.MatrixN n)
def α : V ξ → ℕ
  | none => n
  | some ⟨i,j⟩ => r (A i) (ξ i) (j.val+1)

def param : V ξ → ℂ
  | none => -∑ i, (ξ i).getD 0 0
  | some ⟨i,j⟩ => (ξ i).getD j.val 0 - (ξ i).getD (j.val+1) 0

structure Chains : Prop where
  len : ∀ i, 2 ≤ (ξ i).length
  start : ∀ i, r (A i) (ξ i) 0 = n
  stop : ∀ i, r (A i) (ξ i) (ξ i).length = 0
  drop : ∀ i j, j < (ξ i).length → r (A i) (ξ i) (j+1) < r (A i) (ξ i) j
  convex : ∀ i j, j+1 < (ξ i).length →
    r (A i) (ξ i) (j+1) - r (A i) (ξ i) (j+2) ≤
    r (A i) (ξ i) j - r (A i) (ξ i) (j+1)
  tr : ∀ i, (A i).trace = ∑ j ∈ range (ξ i).length, (ξ i).getD j 0 *
    ((r (A i) (ξ i) j - r (A i) (ξ i) (j+1) : ℕ) : ℂ)
  strict : 2*n < ∑ i, r (A i) (ξ i) 1

variable {ξ A} (h : Chains ξ A)
include h

theorem pos (hn : 0 < n) (x : V ξ) : 0 < α ξ A x := by
  rcases x with _|⟨i,j⟩
  · exact hn
  · exact Nat.zero_lt_of_lt (h.drop i (j.val+1) (by omega))

theorem unequal (x y : V ξ) (he : E ξ x y) : α ξ A x ≠ α ξ A y := by
  have first (i : Fin m) : r (A i) (ξ i) 1 < n := by
    have hd := h.drop i 0 (by have := h.len i; omega)
    rwa [h.start] at hd
  rcases x with _|⟨i,j⟩ <;> rcases y with _|⟨l,k⟩ <;> simp only [E,α] at *
  · rw [he]; exact (first l).ne'
  · rw [he]; exact (first i).ne
  obtain ⟨rfl,hor⟩ := he
  rcases hor with h1|h1
  · rw [← h1]; exact (h.drop i (j.val+1) (by omega)).ne'
  · rw [← h1]; exact (h.drop i (k.val+1) (by omega)).ne

theorem up (x : V ξ) (hx : x ≠ none) :
    ∃ y, E ξ y x ∧ α ξ A y = (match x with
      | none => 0 | some ⟨i,j⟩ => r (A i) (ξ i) j.val) ∧ α ξ A x < α ξ A y := by
  rcases x with _|⟨i,j⟩
  · contradiction
  have hd := h.drop i j.val (by omega)
  by_cases hz : j.val = 0
  · refine ⟨none,hz,?_,?_⟩ <;> simp only [α, hz, h.start] at *
    exact hd
  · refine ⟨some ⟨i,⟨j.val-1,by omega⟩⟩, ⟨rfl,Or.inl (by simp; omega)⟩,?_,?_⟩ <;>
      simp only [α, Nat.sub_add_cancel (by omega : 1 ≤ j.val)]
    assumption

theorem strict_center : 2 * α ξ A none < ∑ v, if E ξ none v then α ξ A v else 0 := by
  rw [Fintype.sum_option,Fintype.sum_sigma]
  rw [ite_eq_right (by simp [E]), zero_add]
  refine h.strict.trans_le (sum_le_sum fun i _ => ?_)
  let j : Fin ((ξ i).length - 1) := ⟨0, by have := h.len i; omega⟩
  apply le_trans _ (single_le_sum (f := fun k : Fin ((ξ i).length-1) =>
    if E ξ none (some ⟨i,k⟩) then α ξ A (some ⟨i,k⟩) else 0) (fun _ _ => Nat.zero_le _) (mem_univ j))
  simp [j,E,α]

theorem cartan (x : V ξ) : 2 * α ξ A x ≤ ∑ v, if E ξ x v then α ξ A v else 0 := by
  cases x with
  | none => exact (strict_center h).le
  | some b =>
    rcases b with ⟨i,j⟩
    obtain ⟨y,hy,eqy,hlt⟩ := up h (some ⟨i,j⟩) (by simp)
    change α ξ A y = r (A i) (ξ i) j.val at eqy
    let x : V ξ := some ⟨i,j⟩
    let f : V ξ → ℕ := fun v => if E ξ x v then α ξ A v else 0
    have fy : f y = r (A i) (ξ i) j.val := by
      unfold f
      rw [ite_eq_left (symm ξ _ _ hy), eqy]
    have hc := h.convex i j.val (by omega)
    have hd := h.drop i j.val (by omega)
    have hd' := h.drop i (j.val+1) (by omega)
    change 2 * r (A i) (ξ i) (j.val+1) ≤ ∑ v, f v
    by_cases he : j.val+2 = (ξ i).length
    · have hf : f y ≤ ∑ v, f v := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)
      rw [he, h.stop] at hc
      omega
    · let z : V ξ := some ⟨i, ⟨j.val+1,by omega⟩⟩
      have hz : E ξ x z := by simp [x,z,E]
      have ez : α ξ A z = r (A i) (ξ i) (j.val+2) := rfl
      have hne : y ≠ z := fun heq => by rw [heq,ez] at eqy; exact (hd'.trans hd).ne eqy
      have hf : ∑ v ∈ ({y,z} : Finset (V ξ)), f v ≤ ∑ v, f v :=
        sum_le_sum_of_subset (subset_univ _)
      have fz : f z = r (A i) (ξ i) (j.val+2) := by
        unfold f
        rw [ite_eq_left hz,ez]
      rw [sum_pair hne, fy, fz] at hf
      omega

end
end Width.Star
