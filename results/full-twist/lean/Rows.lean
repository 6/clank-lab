/- Descending rows, squared band generators and the two half-twist recurrences. -/
import Presentation
namespace Spokes
noncomputable section

theorem descend_succ (lo len : ℕ) : descend lo (len+1) = c (lo+len) ++ descend lo len := by
  simp only [descend, List.range'_1_concat, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.flatMap_cons]

variable {G : Type} [Group G] (g : ℕ → G)
abbrev row (m : ℕ) := val g (descend 1 m)
abbrev delta (m : ℕ) := val g (half m)
abbrev A (i j : ℕ) := val g (square (i,j))
abbrev D (m : ℕ) := FreeGroup.mk (descend 1 m)

theorem D_succ (m : ℕ) : D (m+1) = X (m+1) * D m := by
  unfold D
  rw [descend_succ, Nat.add_comm 1, mk_append, mk_c]

@[simp] theorem D_zero : D 0 = 1 := rfl
@[simp] theorem row_zero : row g 0 = 1 := val_nil _
@[simp] theorem delta_zero : delta g 0 = 1 := val_nil _
theorem row_succ (m : ℕ) : row g (m+1) = g (m+1) * row g m := by
  unfold row
  rw [descend_succ, Nat.add_comm 1, val_append, val_c]

theorem delta_succ (m : ℕ) : delta g (m+1) = delta g m * row g m := val_append _ _ _

theorem A_next (i : ℕ) : A g i (i+1) = g i * g i := by
  unfold A square
  dsimp only
  rw [show i+1-i-1=0 by omega]
  change val g (conj [] (c i ++ c i)) = _
  simp only [val_conj, val_append, val_c, val_nil, inv_one, one_mul, mul_one]

theorem A_step {i j : ℕ} (h : i < j) : A g i (j+1) = g j * A g i j * (g j)⁻¹ := by
  unfold A square
  dsimp only
  rw [show j+1-i-1=j-i-1+1 by omega, descend_succ, show i+1+(j-i-1)=j by omega]
  simp only [val_conj, val_append, val_c, mul_inv_rev, mul_assoc]

def rise : ℕ → G
| 0 => 1
| m+1 => rise m * g (m+1)

theorem commute_row {x : G} {m : ℕ} (h : ∀ i, 1 ≤ i → i ≤ m → Commute x (g i)) :
    Commute x (row g m) := by
  induction m with
  | zero => rw [row_zero]; exact Commute.one_right _
  | succ m ih =>
    rw [row_succ]
    exact (h _ (by omega) le_rfl).mul_right (ih fun i hi il => h i hi (by omega))

theorem commute_delta {x : G} {m : ℕ} (h : ∀ i, 1 ≤ i → i < m → Commute x (g i)) :
    Commute x (delta g m) := by
  induction m with
  | zero => rw [delta_zero]; exact Commute.one_right _
  | succ m ih =>
    rw [delta_succ]
    exact (ih fun i hi il => h i hi (by omega)).mul_right
      (commute_row g fun i hi il => h i hi (by omega))

variable {g}
theorem delta_rise {m n} (art : Art n g) (hm : m < n) :
    delta g (m+1) = rise g m * delta g m := by
  induction m with
  | zero => simp [delta_succ, rise]
  | succ m ih =>
    have com : Commute (g (m+1)) (delta g m) :=
      commute_delta _ fun i hi il => (art.far hi (by omega) hm).symm
    rw [delta_succ]
    conv => lhs; rw [ih (by omega)]
    rw [row_succ, rise, delta_succ, ← mul_assoc, mul_assoc (rise g m), ← com.eq]
    simp only [mul_assoc]

theorem product_cons (g : ℕ → G) (i j : ℕ) (s : Events) :
    val g (product ((i,j)::s)) = val g (product s) * A g i j := by
  simp only [product, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
    val_append, A]

@[simp] theorem product_nil (g : ℕ → G) : val g (product []) = 1 := val_nil _

end
end Spokes
