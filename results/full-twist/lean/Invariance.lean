/- Invariance under the Artin action and the equality of the two transport tests. -/
import Action
namespace Spokes
noncomputable section

private theorem pair_S_base (k i j : ℕ) (f : Test) :
    E (S k (X i)) (S k (X j)) f = E (X i) (X j) (fun t => f (S k t)) := by
  by_cases a : i = k ∨ i = k+1
  · by_cases b : j = k ∨ j = k+1
    · rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
        simp [S_X, E_mul, E_mul', E_inv, E_inv', E_XX, entry, mul_assoc] <;> abel
    have b0 : j ≠ k := by omega
    have b1 : j ≠ k+1 := by omega
    have h : k+1 < j ↔ k < j := by omega
    rcases a with a|a <;> subst i <;>
      simp [S_X, b0, b1, Ne.symm b0, Ne.symm b1, E_mul, E_inv, E_XX, entry, mul_assoc, h]
    split_ifs <;> abel
  have a0 : i ≠ k := by omega
  have a1 : i ≠ k+1 := by omega
  by_cases b : j = k ∨ j = k+1
  · have h : i < k+1 ↔ i < k := by omega
    rcases b with b|b <;> subst j <;>
      simp [S_X, a0, a1, E_mul', E_inv', E_XX, entry, mul_assoc, h]
    split_ifs <;> abel
  have b0 : j ≠ k := by omega
  have b1 : j ≠ k+1 := by omega
  simp [S_X, a0, a1, b0, b1, E_XX, entry]

theorem pair_S (k : ℕ) (u v : F) (f : Test) :
    E (S k u) (S k v) f = E u v (fun z => f (S k z)) :=
  extend_pair (S k) (S k) (MonoidHom.id F) (MonoidHom.id F) (S k)
    (fun t x => map_mul _ t x) (fun t x => map_mul _ x t) (pair_S_base k) u v f

theorem pair_T {i j : ℕ} (h : i < j) (u v : F) (f : Test) :
    E (T i j u) (T i j v) f = E u v (fun z => f (T i j z)) := by
  induction j, h using Nat.le_induction generalizing u v f with
  | base => simp only [S_sq, pair_S]
  | succ j hj ih =>
    obtain ⟨u, rfl⟩ := S_onto j u
    obtain ⟨v, rfl⟩ := S_onto j v
    simp only [S_conj (show i < j from hj), pair_S, ih]

theorem Z_step {i j : ℕ} (h : i < j) (u v : F) : Z (T i j u) v ↔ Z u (B i j v) := by
  constructor
  · intro hz f
    have g := pair_T h u (B i j v) (fun z => f (B i j z))
    simp only [TB h, BT h] at g
    exact g.symm.trans (hz _)
  · intro hz f
    have g := pair_T h u (B i j v) f
    rw [TB h] at g
    exact g.trans (hz _)

def Ordered (s : Events) : Prop := ∀ e ∈ s, e.1 < e.2
theorem frame_ordered {m i j s} (fr : Frame m i j s) : Ordered (core m s) := by
  rintro ⟨a,b⟩ h
  have mem := (List.mem_filter.mp h).1
  rcases fr.2.2.2.2.2 with ⟨r,c⟩|⟨l,r,c⟩
  · exact ((c.2.1 a b).mp (by simp [mem])).2.1
  · exact ((c.2.1 a b).mp (by simp [mem])).2.1

theorem Z_go {s} (ord : Ordered s) (u v : F) : Z (go s u) v ↔ Z u (back s v) := by
  induction s generalizing u with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    have h : a < b := ord (a,b) (by simp)
    rw [go_cons, back_cons, ih (fun e he => ord e (List.mem_cons_of_mem _ he)), Z_step h]

end
end Spokes
