import Quartic.SeedGeneric
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

namespace QuarticSeed.Generic

open scoped BigOperators

private def covarianceEquiv (n : ℕ) :
    Covariance n ≃ (Σ i : Fin n, {j : Fin n // i ≤ j}) where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  invFun p := ⟨(p.1, p.2.1), p.2.2⟩
  left_inv := by rintro ⟨⟨a,b⟩,hab⟩; rfl
  right_inv := by rintro ⟨a,b,hab⟩; rfl

private def slotEquiv (n : ℕ) : Slot n ≃ Unit ⊕ Fin n ⊕ Covariance n where
  toFun
    | .weight => .inl ()
    | .mean a => .inr (.inl a)
    | .covariance ab => .inr (.inr ab)
  invFun
    | .inl _ => .weight
    | .inr (.inl a) => .mean a
    | .inr (.inr ab) => .covariance ab
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with u | a | ab <;> rfl

private theorem sum_upper_interval (n : ℕ) :
    (∑ i : Fin n, (n - i.val)) = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Nat.choose_succ_succ']
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    simp_rw [Nat.add_sub_add_right]
    rw [ih, Nat.choose_one_right, Nat.add_comm]

theorem covariance_count (n : ℕ) : Fintype.card (Covariance n) = (n + 1).choose 2 := by
  rw [Fintype.card_congr (covarianceEquiv n), Fintype.card_sigma]
  convert sum_upper_interval n using 1
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = Fintype.card (Set.Ici i) :=
      @Fintype.card_congr _ _ (Subtype.fintype (LE.le i)) (Set.instFintypeIci i) (Equiv.refl _)
    _ = _ := (Fintype.card_Ici i).trans (Fin.card_Ici i)

theorem columns_length (n k : ℕ) : (Witness.columns n k).length = k * (n + 2).choose 2 := by
  let : Fintype (Slot n) := Fintype.ofEquiv _ (slotEquiv n).symm
  let indices := Equiv.ofBijective (columnAt n k)
    ⟨(columns_nodup n k).injective_get, List.get_surjective_iff.mpr fun x => column_mem x⟩
  have h := Fintype.card_congr indices
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at h
  rw [h, Fintype.card_congr (slotEquiv n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_fin, covariance_count, Nat.choose_succ_succ' (n + 1) 1,
    Nat.choose_one_right]
  congr 1
  simp only [show 1 + 1 = 2 by decide]
  omega

end QuarticSeed.Generic
