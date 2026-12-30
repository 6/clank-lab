/- Square of the Artin action and conjugation along an interval. -/
import Transports

namespace Spokes
noncomputable section

def S (i : ℕ) : EndF := FreeGroup.lift fun k =>
  if k = i then X (i+1) else if k = i+1 then X (i+1) * X i * (X (i+1))⁻¹ else X k

theorem S_X (i k : ℕ) : S i (X k) =
    if k = i then X (i+1) else if k = i+1 then X (i+1) * X i * (X (i+1))⁻¹ else X k :=
  FreeGroup.lift_apply_of

theorem S_onto (i : ℕ) : Function.Surjective (S i) := by
  intro u
  induction u using FreeGroup.induction_on with
  | one => exact ⟨1, map_one _⟩
  | of k =>
    change ∃ x, S i x = X k
    by_cases a : k = i
    · exact ⟨(X i)⁻¹ * X (i+1) * X i, by simp [a, S_X, mul_assoc]⟩
    by_cases b : k = i+1
    · exact ⟨X i, by simp [b, S_X]⟩
    exact ⟨X k, by simp [S_X, a, b]⟩
  | inv_of _ ih => obtain ⟨x,hx⟩ := ih; exact ⟨x⁻¹, by rw [map_inv, hx]⟩
  | mul _ _ ha hb =>
    obtain ⟨a,h⟩ := ha
    obtain ⟨b,k⟩ := hb
    exact ⟨a*b, by rw [map_mul, h, k]⟩

theorem S_sq (i : ℕ) (u : F) : T i (i+1) u = S i (S i u) := by
  suffices h : T i (i+1) = (S i).comp (S i) from DFunLike.congr_fun h u
  apply FreeGroup.ext_hom
  intro k
  change T i (i+1) (X k) = S i (S i (X k))
  by_cases h : k = i
  · simp [h, T_X, S_X]
  by_cases g : k = i+1
  · simp [g, T_X, S_X, mul_assoc]
  have : k < i ∨ i+1 < k := by omega
  simp [T_X, this, S_X, g, h]

theorem S_conj {i j : ℕ} (h : i < j) (u : F) :
    T i (j+1) (S j u) = S j (T i j u) := by
  suffices eq : (T i (j+1)).comp (S j) = (S j).comp (T i j) from DFunLike.congr_fun eq u
  apply FreeGroup.ext_hom
  intro k
  change T i (j+1) (S j (X k)) = S j (T i j (X k))
  have ij := h.trans (Nat.lt_succ_self j)
  have n := not_lt_of_ge h.le
  have p := not_lt_of_ge ij.le
  by_cases a : k = i
  · simp [a, S_X, T_X, h.ne, ij.ne, p, n]
  by_cases b : k = j
  · simp [b, S_X, T_X, h.ne', ij.ne', h.ne, ij.ne, p, n]
  by_cases c : k = j+1
  · simp [c, S_X, T_X, h.ne', ij.ne', p, n, mul_assoc]
  have eq : (k < i ∨ j+1 < k) ↔ (k < i ∨ j < k) := by omega
  simp only [S_X, T_X, eq, a, b, c, ↓reduceIte]
  by_cases d : k < i ∨ j < k <;> simp [d, S_X, h.ne, ij.ne, b, c]

theorem BT {i j : ℕ} (h : i < j) (u : F) : B i j (T i j u) = u := by
  suffices eq : (B i j).comp (T i j) = MonoidHom.id F from DFunLike.congr_fun eq u
  apply FreeGroup.ext_hom
  intro k
  change B i j (T i j (X k)) = X k
  rw [T_X]
  have n := not_lt_of_ge h.le
  split_ifs with a b c
  · simp [B_X, a]
  · subst k; simp [B_X, n, h.ne', mul_assoc]
  · subst k; simp [B_X, n, h.ne', mul_assoc]
  · simp [B_X, n, h.ne', a, b, c, mul_assoc]

theorem TB {i j : ℕ} (h : i < j) (u : F) : T i j (B i j u) = u := by
  suffices eq : (T i j).comp (B i j) = MonoidHom.id F from DFunLike.congr_fun eq u
  apply FreeGroup.ext_hom
  intro k
  change T i j (B i j (X k)) = X k
  rw [B_X]
  have n := not_lt_of_ge h.le
  split_ifs with a b c
  · simp [T_X, a]
  · subst k; simp [T_X, n, h.ne', mul_assoc]
  · subst k; simp [T_X, n, h.ne', mul_assoc]
  · simp [T_X, n, h.ne', a, b, c, mul_assoc]

end
end Spokes
