/- Check word equality by evaluating in every group with the indicated Artin generators. -/
import Extreme
import Mathlib.Algebra.Group.End
namespace Spokes
noncomputable section
open FreeGroup (mk)

variable {G : Type} [Group G]

structure Art (n : ℕ) (g : ℕ → G) : Prop where
  far : ∀ {i j}, 1 ≤ i → i+1 < j → j < n → Commute (g i) (g j)
  near : ∀ {i}, 1 ≤ i → i+1 < n →
    g i * g (i+1) * g i = g (i+1) * g i * g (i+1)

theorem Art.smaller {n m} {g : ℕ → G} (a : Art n g) (h : m ≤ n) : Art m g where
  far hi ij hj := a.far hi ij (lt_of_lt_of_le hj h)
  near hi hn := a.near hi (lt_of_lt_of_le hn h)

def val (g : ℕ → G) (v : Word) : G := FreeGroup.lift g (mk v)

@[simp] theorem val_c (g : ℕ → G) (i : ℕ) : val g (c i) = g i := FreeGroup.lift_apply_of
@[simp] theorem val_nil (g : ℕ → G) : val g [] = 1 := map_one _
theorem val_append (g : ℕ → G) (u v : Word) : val g (u ++ v) = val g u * val g v :=
  map_mul (FreeGroup.lift g) (mk u) (mk v)
@[simp] theorem val_revInv (g : ℕ → G) (v : Word) : val g (revInv v) = (val g v)⁻¹ := by
  simp only [val, mk_revInv, map_inv]
theorem val_conj (g : ℕ → G) (v w : Word) :
    val g (conj v w) = val g v * val g w * (val g v)⁻¹ := by
  simp only [conj, val_append, val_revInv]

theorem Art.respects {n} {g : ℕ → G} (a : Art n g) {v w} (h : Cong (Artin n) v w) :
    val g v = val g w := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ x y => exact x.trans y
  | ctxt _ _ _ ih => simp only [val_append, ih]
  | cancel i s => exact congrArg (FreeGroup.lift g) (free_iff.mp (.cancel i s))
  | step h =>
    cases h with
    | far i j hi ij hj => simpa only [val_append, val_c] using (a.far hi ij hj).eq
    | near i hi hn => simpa only [val_append, val_c] using a.near hi hn

private def rel (n : ℕ) : Setoid Word :=
  ⟨Cong (Artin n), .mk Cong.refl (fun h => h.symm) (fun h g => h.trans g)⟩
private abbrev Q (n : ℕ) := Quotient (rel n)
private def q (n : ℕ) (w : Word) : Q n := Quotient.mk _ w

private instance (n : ℕ) : Monoid (Q n) where
  mul x y := Quotient.liftOn₂ x y (fun u v => q n (u ++ v)) (by
    intro a b c d h k
    apply Quotient.sound
    change Cong (Artin n) _ _
    apply Cong.trans (v := c ++ b)
    · exact Cong.ctxt [] b h
    · simpa only [List.append_nil] using Cong.ctxt (moves := Artin n) c [] k)
  one := q n []
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun u v w =>
    congrArg (q n) (List.append_assoc u v w)
  one_mul x := Quotient.inductionOn x fun _ => rfl
  mul_one x := Quotient.inductionOn x fun u => congrArg (q n) (List.append_nil u)

private theorem q_mul (n : ℕ) (u v : Word) : q n (u ++ v) = q n u * q n v := rfl

private theorem q_equal (n : ℕ) {u v : Word} (h : mk u = mk v) : q n u = q n v := by
  apply Quotient.sound
  change Cong (Artin n) _ _
  have eq := free_iff.mpr h
  clear h
  induction eq with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ a b => exact .trans a b
  | ctxt l r _ ih => exact .ctxt l r ih
  | cancel i s => exact .cancel i s
  | step h => contradiction

private theorem q_inv {n} (x : Q n) : ∃ y, y * x = 1 := by
  induction x using Quotient.inductionOn with
  | _ w =>
    refine ⟨q n (revInv w), ?_⟩
    change q n (revInv w ++ w) = q n []
    exact q_equal _ (by rw [mk_append, mk_revInv, inv_mul_cancel, mk_nil])

private instance (n : ℕ) : Group (Q n) where
  inv x := (q_inv x).choose
  inv_mul_cancel x := (q_inv x).choose_spec

private def gen (n i : ℕ) := q n (c i)
private theorem art_gen (n : ℕ) : Art n (gen n) where
  far hi hij hj := Quotient.sound (s := rel n) (Artin.far _ _ hi hij hj |> Cong.step)
  near hi hn := Quotient.sound (s := rel n) (Artin.near _ hi hn |> Cong.step)

private theorem val_gen (n : ℕ) (w : Word) : val (gen n) w = q n w := by
  induction w with
  | nil => exact val_nil _
  | cons x l ih =>
    obtain ⟨i,s⟩ := x
    change val _ ([(i,s)] ++ l) = q n ([(i,s)] ++ l)
    rw [val_append, q_mul, ih]
    cases s
    · change val _ (revInv (c i)) * _ = _
      rw [val_revInv, val_c]
      congr 1
      apply inv_eq_of_mul_eq_one_right
      exact Quotient.sound (s := rel n) (Cong.cancel i true)
    · rw [show [(i,true)] = c i from rfl, val_c]; rfl

theorem art_all {n v w} (h : ∀ {G : Type} [Group G] (g : ℕ → G), Art n g → val g v = val g w) :
    Cong (Artin n) v w := by
  have eq := h _ (art_gen n)
  rw [val_gen, val_gen] at eq
  exact Quotient.exact eq

theorem trivialBraid : Full 1 := by
  intro w cy
  cases w with
  | nil => exact .refl _
  | cons a l =>
    obtain ⟨h,k,t⟩ := cy.labels a (by simp)
    omega

theorem emptySpokes : Boundary 0 := by
  intro w cy
  cases w with
  | nil => exact .refl _
  | cons a l =>
    obtain ⟨h,k,t⟩ := cy.labels a (by simp)
    omega

end
end Spokes
