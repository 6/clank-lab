import CyclicResultants.Factors

/-! Every rival specializes to the same choice of one node per block. -/
noncomputable section
namespace SZ.Local

variable {K E : Type} [Field K] [Field E] {g : ℕ} {S : Fin g → Finset K} {a : Fin g → K}
  {j : K →+* E} {O : ValuationSubring E} {w v : Fin g → E} {t : E}

lemma scale (hj : ∀ x, j x ∈ O) (ht : t ≠ 0) (ht' : t ∈ O.nonunits)
    (hw : ∀ i, w i / t - 1 ∈ O.nonunits) (i : Fin g) :
    w i ≠ 0 ∧ w i ∈ O.nonunits := by
  have hz := (near_const hj (one_ne_zero : (1 : K) ≠ 0) (x := w i / t)
    (by simpa using hw i)).1
  have he : w i / t ∈ O := by
    simpa using O.add_mem _ _ (integral (hw i)) O.one_mem
  refine ⟨fun h => hz (by simp [h]), ?_⟩
  simpa [ht] using mul_small he ht'

lemma unit_U (h : Good S a) (hj : ∀ x, j x ∈ O) (hw : ∀ i, w i ∈ O.nonunits)
    (i : Fin g) : U j S a w i ≠ 0 ∧ (U j S a w i)⁻¹ ∈ O :=
  near_const hj (u_ne h i) (u_close hj hw S a i)

lemma int_U (hj : ∀ x, j x ∈ O) (hw : ∀ i, w i ∈ O.nonunits)
    (S : Fin g → Finset K) (a : Fin g → K) (i : Fin g) : U j S a w i ∈ O := by
  simpa using O.add_mem _ _ (integral (u_close hj hw S a i)) (hj (U₀ S a i))

lemma safe (h : Good S a) (hj : ∀ x, j x ∈ O)
    (hw : ∀ i, w i ∈ O.nonunits) (hn : ∀ i, w i ≠ 0) :
    Safe (liftSets j S) (j ∘ a) w := by
  constructor
  · have h2 : H a 2 ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (h.away i _ (h.mem i)).symm
    simpa [j_two] using (near_const hj h2 (v_close hj hw a 2)).1
  · intro i
    rw [factor h]
    exact mul_ne_zero (hn i) (unit_U h hj hw i).1

lemma small_point (h : Good S a) (hj : ∀ x, j x ∈ O)
    (hw : ∀ i, w i ∈ O.nonunits)
    (he : Same (liftSets j S) (j ∘ a) w v) (i : Fin g) :
    ∃ x ∈ S i, V (j ∘ a) v (j x) ∈ O.nonunits := by
  have hp : P (liftSets j S) (j ∘ a) w i ∈ O.nonunits := by
    rw [factor h]
    exact small_mul (hw i) (int_U hj hw S a i)
  have hv : P (liftSets j S) (j ∘ a) v i ∈ O.nonunits := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.2 i).symm with hv | hv
    · exact hv.symm ▸ hp
    · rw [hv]
      exact O.nonunits.neg_mem hp
  rw [P, liftSets, Finset.prod_map] at hv
  exact some_small _ _ hv

def Interpolation (E : Type) [Field E] (g : ℕ) : Prop :=
  ∀ (a w c : Fin g → E), Function.Injective c → ∀ x : E,
    V a w x = H c x + ∑ i, V a w (c i) *
      ∏ k ∈ Finset.univ.erase i, ((x - c k) / (c i - c k))

lemma extreme (hi : Interpolation E g) (h : Good S a) (hj : ∀ x, j x ∈ O)
    (hw : ∀ i, w i ∈ O.nonunits) (he : Same (liftSets j S) (j ∘ a) w v) :
    ∀ i, v i ∈ O.nonunits := by
  choose c hc hsmall using small_point h hj hw he
  have hx : V (j ∘ a) v 2 - j (H c 2) ∈ O.nonunits := by
    rw [hi _ _ (j ∘ c) (j.injective.comp (distinct h hc)), ← h_const, j_two,
      add_sub_cancel_left]
    apply O.nonunits.sum_mem
    intro i _
    apply small_mul (hsmall i)
    apply O.toSubring.prod_mem
    intro k _
    simpa [map_div₀, j_two] using hj ((2 - c k) / (c i - c k))
  have hv : V (j ∘ a) v 2 = V (j ∘ a) w 2 := by
    simp only [V, l_two h j, mul_one, he.1]
  rw [hv] at hx
  have hy := v_close hj hw a 2
  rw [j_two] at hy
  have ec : c = a := h.extreme c hc (sub_eq_zero.mp (tiny_const hj (by
    rw [map_sub]
    simpa using O.nonunits.sub_mem hy hx)))
  subst c
  intro i
  have ha := hsmall i
  rw [v_diag] at ha
  have hn : j (L a i (a i)) ≠ 0 := (map_ne_zero j).mpr (l_diag h i)
  have hu : (j (L a i (a i)))⁻¹ ∈ O := by simpa using hj (L a i (a i))⁻¹
  simpa [mul_assoc, hn] using small_mul ha hu
end SZ.Local
