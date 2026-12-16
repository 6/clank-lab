import Route

/- In a union bound we only need to cover worlds
   with positive weight. The multiplier stays outside the event. -/
namespace Potts

open scoped Classical
variable {d q : Nat} {t : Odds} {N : Nat}

private theorem addBound (E F H : State d q → Prop)
    (h : ∀ f ∈ worlds d q N, 0 < weight t N f → E f → F f ∨ H f) :
    mass d q t N E ≤ mass d q t N F + mass d q t N H := by
  unfold mass
  generalize worlds d q N = ws at *
  induction ws with
  | nil => simp
  | cons f fs ih =>
    have tail := ih (fun g hg => h g (List.mem_cons_of_mem f hg))
    have head : (if E f then weight t N f else 0) ≤
        (if F f then weight t N f else 0) + (if H f then weight t N f else 0) := by
      have hf := h f (by simp)
      split <;> split <;> split <;> grind
    simp only [List.map_cons, List.sum_cons]
    omega

theorem eventBound {E F : State d q → Prop}
    (h : ∀ f ∈ worlds d q N, 0 < weight t N f → E f → F f) :
    mass d q t N E ≤ mass d q t N F := by
  have he : mass d q t N (fun _ => False) = 0 := by
    unfold mass
    induction worlds d q N <;> simp_all
  have := addBound (t := t) (N := N) E F (fun _ => False)
    (fun f hw hp e => .inl (h f hw hp e))
  omega

theorem unionBound {α : Type} (xs : List α) (E : State d q → Prop)
    (F : α → State d q → Prop) (b M : Nat)
    (h : ∀ f ∈ worlds d q N, 0 < weight t N f → E f → ∃ x ∈ xs, F x f)
    (bound : ∀ x ∈ xs, b * mass d q t N (F x) ≤ M) :
    b * mass d q t N E ≤ xs.length * M := by
  induction xs generalizing E with
  | nil =>
    have he : mass d q t N E ≤ mass d q t N (fun _ => False) :=
      eventBound (by simpa using h)
    have hz : mass d q t N (fun _ => False) = 0 := by
      unfold mass
      induction worlds d q N <;> simp_all
    simp [show mass d q t N E = 0 by omega]
  | cons x xs ih =>
    let H := fun f => ∃ a ∈ xs, F a f
    have hu := addBound (N := N) (t := t) E (F x) H (by
      intro f hw hp he
      obtain ⟨a, ha, hfa⟩ := h f hw hp he
      rcases List.mem_cons.mp ha with rfl | ht
      · exact .inl hfa
      · exact .inr ⟨a, ht, hfa⟩)
    have ht := ih H (fun _ _ _ e => e) (fun a ha => bound a (by simp [ha]))
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left b hu)
    rw [Nat.mul_add]
    exact Nat.add_le_add (bound x (by simp)) ht
end Potts
