import Std

namespace PegProduct

structure Board (V : Type) where
  adj : V → V → Prop

def product (G : Board V) (H : Board W) : Board (V × W) :=
  ⟨fun x y => (x.1 = y.1 ∧ H.adj x.2 y.2) ∨ (x.2 = y.2 ∧ G.adj x.1 y.1)⟩

def Jump (G : Board V) (s t : V → Prop) : Prop :=
  ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.adj a b ∧ G.adj b c ∧
    s a ∧ s b ∧ ¬ s c ∧ ∀ v, t v ↔ v = c ∨ (s v ∧ v ≠ a ∧ v ≠ b)

inductive Trace (G : Board V) : (V → Prop) → List (V → Prop) → (V → Prop) → Prop where
  | nil (s) : Trace G s [s] s
  | cons : Jump G s t → Trace G t ss u → Trace G s (s :: ss) u

inductive Walk (G : Board V) : V → V → Prop where
  | refl (v) : Walk G v v
  | extend : Walk G u v → G.adj v w → Walk G u w

def Good (G : Board V) := (∀ v, ¬ G.adj v v) ∧
  (∀ u v, G.adj u v → G.adj v u) ∧ (∀ u v, Walk G u v)

def Claim := ∀ (g h : Nat), 2 ≤ g → 2 ≤ h →
  ∀ (G : Board (Fin g)) (H : Board (Fin h)), Good G → Good H →
  ∀ x, ∃ y states, Trace (product G H) (fun v => v ≠ x) states (fun v => v = y)

def star (m : Nat) : Board (Fin (m+1)) :=
  ⟨fun u v => u ≠ v ∧ (u.val = 0 ∨ v.val = 0)⟩

def Mixed (s : V → Prop) (fiber : V → Prop) :=
  (∃ x, fiber x ∧ s x) ∧ ∃ y, fiber y ∧ ¬ s y

def Tile (m n : Nat) := ∀ x y, (product (star m) (star n)).adj x y →
  ∃ states, Trace (product (star m) (star n)) (fun v => v ≠ x) states (fun v => v = y) ∧
    (∀ i, ∃ s ∈ states, Mixed s (fun v => v.1 = i)) ∧
    (∀ j, ∃ s ∈ states, Mixed s (fun v => v.2 = j))

structure Inputs : Prop where
  assembly : (∀ m n, 0 < m → 0 < n → Tile m n) → Claim
  transpose : ∀ m n, Tile m n → Tile n m
  thin : ∀ n, 0 < n → Tile 1 n
  basis : ∀ m n, 2 ≤ m → m ≤ 3 → 2 ≤ n → n ≤ 3 → Tile m n
  pump : ∀ m n, 2 ≤ m → 2 ≤ n → Tile m n → Tile (m+2) n

theorem main_of_inputs (I : Inputs) : Claim := by
  apply I.assembly
  have aux : ∀ k m n : Nat, m+n = k → 0 < m → 0 < n → Tile m n := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro m n eq hm hn
      by_cases a : m = 1
      · subst m; exact I.thin n hn
      by_cases b : n = 1
      · subst n; exact I.transpose 1 m (I.thin m hm)
      by_cases c : 4 ≤ m
      · obtain ⟨v, rfl⟩ : ∃ v, m = v+2 := ⟨m-2, by omega⟩
        exact I.pump v n (by omega) (by omega) (ih (v+n) (by omega) v n rfl (by omega) hn)
      by_cases d : 4 ≤ n
      · obtain ⟨v, rfl⟩ : ∃ v, n = v+2 := ⟨n-2, by omega⟩
        exact I.transpose (v+2) m (I.pump v m (by omega) (by omega)
          (I.transpose m v (ih (m+v) (by omega) m v rfl hm (by omega))))
      exact I.basis m n (by omega) (by omega) (by omega) (by omega)
  exact fun m n => aux (m+n) m n rfl

#print axioms main_of_inputs
end PegProduct
