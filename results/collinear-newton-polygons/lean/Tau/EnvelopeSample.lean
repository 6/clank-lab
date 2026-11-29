import Tau.EnvelopeAffine

namespace TauNewton
namespace Envelope

private theorem card_signature_changes {ι : Type*} [Fintype ι] {n : ℕ}
    (a b : ι → ℚ) (t : Fin (n + 1) → ℚ) (ht : StrictMono t) :
    (Finset.univ.filter fun i : Fin n =>
      (fun j => decide (0 < line (a j) (b j) (t i.castSucc))) ≠
      (fun j => decide (0 < line (a j) (b j) (t i.succ)))).card ≤ Fintype.card ι := by
  apply card_bit_changes (fun i j => decide (0 < line (a j) (b j) (t i)))
  intro i j k hij hne
  have hi : t i.castSucc < t i.succ := ht (by change i.val < i.val + 1; omega)
  have hj : t i.succ ≤ t j.castSucc := ht.monotone (by
    change i.val + 1 ≤ j.val
    exact hij)
  have hj' : t i.succ ≤ t j.succ := hj.trans (ht.monotone (by
    change j.val ≤ j.val + 1
    omega))
  by_cases hs : 0 ≤ b k
  · have hmono : Monotone (line (a k) (b k)) := fun _ _ h =>
      add_le_add_right (mul_le_mul_of_nonneg_left h hs) _
    by_cases hpos : 0 < line (a k) (b k) (t i.succ)
    · rw [decide_eq_true (hpos.trans_le (hmono hj)), decide_eq_true (hpos.trans_le (hmono hj'))]
    · exact (hne (by
        rw [decide_eq_false (fun h => hpos (h.trans_le (hmono hi.le))), decide_eq_false hpos])).elim
  · have hmono : Antitone (line (a k) (b k)) := fun _ _ h =>
      add_le_add_right (mul_le_mul_of_nonpos_left h (le_of_not_ge hs)) _
    by_cases hpos : 0 < line (a k) (b k) (t i.succ)
    · exact (hne (by rw [decide_eq_true (hpos.trans_le (hmono hi.le)), decide_eq_true hpos])).elim
    · rw [decide_eq_false (fun h => hpos (h.trans_le (hmono hj))),
        decide_eq_false (fun h => hpos (h.trans_le (hmono hj')))]

theorem card_sample {ι α : Type*} [Fintype ι] [DecidableEq α] {n : ℕ}
    (M : Finset α) (a b : α → ℚ) (c d : ι → ℚ)
    (t : Fin (n + 1) → ℚ) (ht : StrictMono t) (q : Fin (n + 1) → α)
    (hbest : ∀ i, Best M a b (t i) (q i))
    (hsep : ∀ i, Set.InjOn (fun r => line (a r) (b r) (t i)) (M : Set α))
    (hpair : Function.Injective (fun i =>
      ((fun j => decide (0 < line (c j) (d j) (t i))), q i))) :
    n + 1 ≤ 4 * M.card + 2 * Fintype.card ι + 2 := by
  classical
  let P := M.filter fun r => 0 ≤ b r
  let N := M.filter fun r => ¬ 0 ≤ b r
  have hP : P ⊆ M := Finset.filter_subset _ _
  have hN : N ⊆ M := Finset.filter_subset _ _
  choose u hu using fun i => exists_bestOption P a b (t i)
  choose v hv using fun i => exists_bestOption N a b (t i)
  have hnP := count_family P a b (Or.inl fun r hr => (Finset.mem_filter.mp hr).2)
    t ht u hu (fun i => (hsep i).mono hP)
  have hnN := count_family N a b (Or.inr fun r hr => le_of_not_ge (Finset.mem_filter.mp hr).2)
    t ht v hv (fun i => (hsep i).mono hN)
  have htotal : P.card + N.card = M.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext r
      simp only [P, N, Finset.mem_union, Finset.mem_filter]
      by_cases h : 0 ≤ b r <;> simp [h]
    · apply Finset.disjoint_left.mpr
      intro r hp hn
      exact (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hp).2
  let bits := fun (i : Fin (n + 1)) (j : ι) => decide (0 < line (c j) (d j) (t i))
  let B := Finset.univ.filter fun i : Fin n => bits i.castSucc ≠ bits i.succ
  let U := Finset.univ.filter fun i : Fin n => u i.castSucc ≠ u i.succ
  let V := Finset.univ.filter fun i : Fin n => v i.castSucc ≠ v i.succ
  have hB : B.card ≤ Fintype.card ι := card_signature_changes c d t ht
  have hU : U.card ≤ 2 * P.card := hnP
  have hV : V.card ≤ 2 * N.card := hnN
  -- Between changes of the signature or family winners, there can be only
  -- two different signature and winner pairs.
  let barrier := (B ∪ U) ∪ V
  have hbar : barrier.card ≤ Fintype.card ι + 2 * M.card := by
    have h1 := Finset.card_union_le B U
    have h2 := Finset.card_union_le (B ∪ U) V
    change ((B ∪ U) ∪ V).card ≤ _
    omega
  have hrestrict (i : Fin (n + 1)) (T : Finset α) (hT : T ⊆ M) (hq : q i ∈ T)
      (r : Option α) (hr : BestOption T a b (t i) r) : some (q i) = r := by
    have h := hbest i
    have hqT : Best T a b (t i) (q i) := ⟨hq, h.2.1, fun r hr => h.2.2 r (hT hr)⟩
    cases r with
    | none => exact ((hr (q i) hq).not_gt h.2.1).elim
    | some r => exact congrArg some (Best.unique ((hsep i).mono hT) hqT hr)
  have hchoose (i : Fin (n + 1)) : some (q i) = u i ∨ some (q i) = v i := by
    by_cases hn : 0 ≤ b (q i)
    · exact Or.inl (hrestrict i P hP (Finset.mem_filter.mpr ⟨(hbest i).1, hn⟩) _ (hu i))
    · exact Or.inr (hrestrict i N hN (Finset.mem_filter.mpr ⟨(hbest i).1, hn⟩) _ (hv i))
  have hgap : ∀ i j : Fin n, i.val + 1 = j.val → i ∈ barrier ∨ j ∈ barrier := by
    intro i j hij
    by_contra! h
    have eqs (k : Fin n) (hk : k ∉ barrier) :
        bits k.castSucc = bits k.succ ∧ u k.castSucc = u k.succ ∧ v k.castSucc = v k.succ := by
      simpa [barrier, B, U, V] using hk
    have hm : i.succ = j.castSucc := Fin.ext hij
    obtain ⟨hb1, hu1, hv1⟩ := eqs i h.1
    obtain ⟨hb2, hu2, hv2⟩ := eqs j h.2
    rw [← hm] at hb2 hu2 hv2
    have hneq (k l : Fin (n + 1)) (hk : k < l) (he : bits k = bits l) :
        some (q k) ≠ some (q l) := by
      intro hq
      have hkl := hpair (Prod.ext he (Option.some.inj hq))
      exact hk.ne hkl
    have hleft : i.castSucc < i.succ := by change i.val < i.val + 1; omega
    have hright : i.succ < j.succ := by rw [hm]; change j.val < j.val + 1; omega
    have h12 := hneq _ _ hleft hb1
    have h23 := hneq _ _ hright hb2
    have h13 := hneq _ _ (hleft.trans hright) (hb1.trans hb2)
    have h1 := hchoose i.castSucc
    have h2 := hchoose i.succ
    have h3 := hchoose j.succ
    rw [← hu1, ← hv1] at h2
    rw [← hu2, ← hv2, ← hu1, ← hv1] at h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals first | exact h12 (h1.trans h2.symm) | exact h23 (h2.trans h3.symm) | exact h13 (h1.trans h3.symm)
  have hcount := card_edges_of_no_consecutive_gap barrier hgap
  omega

end Envelope
end TauNewton
