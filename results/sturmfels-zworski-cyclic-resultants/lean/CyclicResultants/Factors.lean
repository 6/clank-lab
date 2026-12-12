import CyclicResultants.Local

/-! Linear coordinates at the chosen roots and the remaining factors of each product. -/
noncomputable section
namespace SZ.Local
open Finset
variable {K E : Type} [Field K] [Field E] {g : ℕ} {S : Fin g → Finset K} {a : Fin g → K}
  {j : K →+* E} {O : ValuationSubring E} {w v : Fin g → E}

lemma distinct (h : Good S a) {c : Fin g → K} (hc : ∀ i, c i ∈ S i) :
    Function.Injective c := by
  intro i k hik
  by_contra hne
  exact Finset.disjoint_left.mp (h.sep i k hne) (hc i) (hik.symm ▸ hc k)

lemma j_two (j : K →+* E) : j 2 = 2 := by rw [show (2 : K) = 1 + 1 by exact one_add_one_eq_two.symm, map_add, map_one, one_add_one_eq_two]

lemma h_const (j : K →+* E) (a : Fin g → K) (x : K) :
    H (j ∘ a) (j x) = j (H a x) := by simp [H, map_prod]

lemma l_const (j : K →+* E) (a : Fin g → K) (i : Fin g) (x : K) :
    L (j ∘ a) i (j x) = j (L a i x) := by simp [L, map_prod, j_two]

lemma l_two (h : Good S a) (j : K →+* E) (i : Fin g) : L (j ∘ a) i 2 = 1 := by
  refine prod_eq_one fun k _ => div_self ?_
  simpa [j_two] using (show j 2 - j (a k) ≠ 0 from sub_ne_zero.mpr
    (j.injective.ne (h.away _ _ (h.mem k)).symm))

lemma l_diag (h : Good S a) (i : Fin g) : L a i (a i) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun k hk => div_ne_zero ?_ ?_
  · exact sub_ne_zero.mpr ((distinct h h.mem).ne (mem_erase.mp hk).1.symm)
  · exact sub_ne_zero.mpr (h.away _ _ (h.mem k)).symm

lemma h_away (h : Good S a) (i : Fin g) {x : K} (hx : x ∈ S i) (hne : x ≠ a i) :
    H a x ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr ?_
  by_cases hk : i = k
  · exact hk ▸ hne
  · intro he
    exact disjoint_left.mp (h.sep i k hk) hx (he.symm ▸ h.mem k)

lemma v_diag (j : K →+* E) (a : Fin g → K) (w : Fin g → E) (i : Fin g) :
    V (j ∘ a) w (j (a i)) = w i * j (L a i (a i)) := by
  unfold V
  have hz : H (j ∘ a) (j (a i)) = 0 :=
    prod_eq_zero (mem_univ i) (by simp)
  rw [hz, zero_add, sum_eq_single i, l_const]
  · intro k _ hki
    have : L (j ∘ a) k (j (a i)) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hki.symm, mem_univ i⟩) (by simp)
    rw [this, mul_zero]
  · simp

lemma v_close (hj : ∀ x, j x ∈ O) (hw : ∀ i, w i ∈ O.nonunits)
    (a : Fin g → K) (x : K) :
    V (j ∘ a) w (j x) - j (H a x) ∈ O.nonunits := by
  rw [V, h_const, add_sub_cancel_left]
  apply O.nonunits.sum_mem
  intro i _
  rw [l_const]
  exact small_mul (hw i) (hj _)

lemma v_int (hj : ∀ x, j x ∈ O) (hw : ∀ i, w i ∈ O.nonunits)
    (a : Fin g → K) (x : K) : V (j ∘ a) w (j x) ∈ O := by
  simpa using O.add_mem _ _ (integral (v_close hj hw a x)) (hj (H a x))

lemma v_diff (hj : ∀ x, j x ∈ O) {d : E} (hd : ∀ i, (w i - v i) / d ∈ O)
    (a : Fin g → K) (x : K) :
    (V (j ∘ a) w (j x) - V (j ∘ a) v (j x)) / d ∈ O := by
  rw [V, V, add_sub_add_left_eq_sub, ← sum_sub_distrib, div_eq_mul_inv, sum_mul]
  apply O.toSubring.sum_mem
  intro i _
  rw [l_const, ← sub_mul, mul_right_comm, ← div_eq_mul_inv]
  exact O.mul_mem _ _ (hd _) (hj _)

open scoped Classical in
def U (j : K →+* E) (S : Fin g → Finset K) (a : Fin g → K) (w : Fin g → E) (i : Fin g) :=
  j (L a i (a i)) * ∏ x ∈ (S i).erase (a i), V (j ∘ a) w (j x)

open scoped Classical in
def U₀ (S : Fin g → Finset K) (a : Fin g → K) (i : Fin g) :=
  L a i (a i) * ∏ x ∈ (S i).erase (a i), H a x

lemma u_ne (h : Good S a) (i : Fin g) : U₀ S a i ≠ 0 := by
  classical
  exact mul_ne_zero (l_diag h i) (prod_ne_zero_iff.mpr fun _ hx =>
    h_away h i (mem_erase.mp hx).2 (mem_erase.mp hx).1)

lemma factor (h : Good S a) (j : K →+* E) (w : Fin g → E) (i : Fin g) :
    P (liftSets j S) (j ∘ a) w i = w i * U j S a w i := by
  classical
  rw [P, liftSets, prod_map]
  change ∏ x ∈ S i, V (j ∘ a) w (j x) = _
  rw [← mul_prod_erase _ _ (h.mem i), v_diag, mul_assoc]
  rfl

lemma u_close (hj : ∀ x, j x ∈ O) (hw : ∀ i, w i ∈ O.nonunits)
    (S : Fin g → Finset K) (a : Fin g → K) (i : Fin g) :
    U j S a w i - j (U₀ S a i) ∈ O.nonunits := by
  classical
  rw [U, U₀, map_mul, map_prod, ← mul_sub]
  exact mul_small (hj _) (close_prod _ _ _ (fun x _ => v_int hj hw a x)
    (fun _ _ => hj _) (fun x _ => v_close hj hw a x))

lemma u_diff (hj : ∀ x, j x ∈ O) (hw : ∀ i, w i ∈ O.nonunits)
    (hv : ∀ i, v i ∈ O.nonunits) {d : E} (hd : ∀ i, (w i - v i) / d ∈ O)
    (S : Fin g → Finset K) (a : Fin g → K) (i : Fin g) :
    (U j S a w i - U j S a v i) / d ∈ O := by
  classical
  rw [U, U, ← mul_sub, mul_div_assoc]
  exact O.mul_mem _ _ (hj _) (scaled_prod _ _ _ _ (fun x _ => v_int hj hw a x)
    (fun x _ => v_int hj hv a x) (fun x _ => v_diff hj hd a x))

end SZ.Local
