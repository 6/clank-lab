/- Rotate vertex 1 to the last position, retaining the order of events. -/
import Restrict
namespace Spokes

def turn (n : ℕ) (e : Edge) : Edge :=
  if e.1 = 1 then (e.2-1,n) else (e.1-1,e.2-1)
def unturn (n : ℕ) (e : Edge) : Edge :=
  if e.2 = n then (1,e.1+1) else (e.1+1,e.2+1)

theorem Cyclic.turn {n w} (cw : Cyclic n w) : Cyclic n (w.map (Spokes.turn n)) := by
  let block := fun e => [Spokes.turn n e]
  have eq : w.map (Spokes.turn n) = w.flatMap block := by
    clear cw
    induction w with
    | nil => rfl
    | cons e w ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl
  rw [eq]
  have edges := expand_edges (m := n) cw block (unturn n)
    (by simp [block])
    (by
      rintro ⟨i,j⟩ v d mem
      obtain rfl := List.mem_singleton.mp mem
      simp only [Valid] at v
      simp only [Spokes.turn, Valid, unturn]
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega)
    (by
      rintro ⟨i,j⟩ v
      simp only [Valid] at v
      simp only [Valid, unturn, block, Spokes.turn, List.mem_singleton]
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega)
  refine ⟨edges.1,edges.2,?_⟩
  intro i j k lo ij jk hi
  have normal : ∀ a b, 1 ≤ a → (a,b) ∈ block (a+1,b+1) := by
    intro a b ha
    simp [block, Spokes.turn, show a ≠ 0 by omega]
  have wrap : ∀ a, (a,n) ∈ block (1,a+1) := by simp [block, Spokes.turn]
  by_cases e : k = n
  · subst k
    exact (cw.expand_tri edges.1 le_rfl (show 1 < i+1 by omega) (show i+1 < j+1 by omega)
      (by omega) (wrap i) (normal i j lo) (wrap j)).cycle
  · exact cw.expand_tri edges.1 (by omega) (show i+1 < j+1 by omega) (show j+1 < k+1 by omega)
      (by omega) (normal i j lo) (normal j k (by omega)) (normal i k lo)

theorem core_turn {m w} (lab : Labels (m+1) w) :
    core (m-1) (w.map (turn (m+1))) = dropVertex 1 (core m w) := by
  induction w with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    have h : 1 ≤ i ∧ i < j ∧ j ≤ m+1 := lab (i,j) (by simp)
    specialize ih lab.cons.2.2
    rw [List.map_cons, core_cons m i j s]
    by_cases a : i = 1
    · subst i
      simp only [turn, ↓reduceIte, core_cons, ite_eq_right (show ¬m+1 ≤ m-1 by omega), ih]
      split
      · rw [drop_cons, ite_eq_left (Or.inl rfl)]
      · rfl
    · simp only [turn, a, ↓reduceIte, core_cons, ih]
      split_ifs
      · rw [drop_cons, ite_eq_right (by omega : ¬(i = 1 ∨ j = 1))]
        simp only [down, ite_eq_left (show 1 < i by omega), ite_eq_left (show 1 < j by omega)]
      · omega
      · omega
      · rfl

theorem core_drop {m k} (lo : 1 ≤ k) (hk : k ≤ m) (w : Events) :
    core (m-1) (dropVertex k w) = dropVertex k (core m w) := by
  induction w with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    rw [drop_cons, core_cons m i j s]
    by_cases a : i = k ∨ j = k
    · rw [ite_eq_left a, ih]
      split
      · rw [drop_cons, ite_eq_left a]
      · rfl
    · rw [ite_eq_right a, core_cons, ih]
      split_ifs
      · rw [drop_cons, ite_eq_right a]
      · unfold down at *; split_ifs at * <;> omega
      · unfold down at *; split_ifs at * <;> omega
      · rfl

end Spokes
