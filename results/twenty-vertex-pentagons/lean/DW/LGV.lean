import DW.LGVSwap

/-! # Disjoint path families are counted by the determinant -/

namespace DW

open Finset Equiv Lgv in
theorem lgv_statement : LGVStatement := by
  intro n k
  classical
  let A : Fin n → ℤ × ℤ := fun i => (0, 2 * ((i : ℕ) : ℤ))
  let B : Fin n → ℤ × ℤ := fun j => (((2 * j + 1 : ℕ) : ℤ), ((2 * j + 1 : ℕ) : ℤ))
  let Pth : Fin n → Fin n → Finset (List Step) := fun i j =>
    paths (2 * n + k) (2 * ((i : ℕ) : ℤ)) (2 * j + 1) ((2 * j + 1 : ℕ) : ℤ)
  have hP : ∀ i j s, s ∈ Pth i j ↔
      fin (A i) s = B j ∧ ∀ z ∈ visits (A i) s, 0 ≤ z.2 ∧ z.2 < 2 * (n : ℤ) + k := by
    intro i j s
    exact (mem_paths_iff (by have := i.2; omega) s).trans isPath_iff
  let C : Finset ((_ : Perm (Fin n)) × (Fin n → List Step)) :=
    univ.sigma fun σ => Fintype.piFinset fun i => Pth i (σ i)
  have hC : ∀ c, c ∈ C ↔ ∀ i, c.2 i ∈ Pth i (c.1 i) := by simp [C]
  -- the determinant as a signed count
  have h1 : tilingDet n k = ∑ c ∈ C, ((Perm.sign c.1 : ℤˣ) : ℤ) := by
    rw [tilingDet, ← Matrix.det_transpose, Matrix.det_apply', sum_sigma]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [sum_const, Fintype.card_piFinset, nsmul_eq_mul, mul_comm, Nat.cast_prod]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [card_paths]; push_cast; rfl
  -- crossing configurations cancel
  obtain ⟨tr, htr⟩ := exists_pair (Fin n)
  let T : (Fin n → List Step) → Perm (Fin n) := fun f => tr (inc A f (pt (shared A f)))
  let sw : (Fin n → List Step) → (Fin n → List Step) := fun f => tails A (pt (shared A f)) (T f) f
  have h2 : ∑ c ∈ C with (shared A c.2).Nonempty, ((Perm.sign c.1 : ℤˣ) : ℤ) = 0 := by
    have key : ∀ f, (shared A f).Nonempty → (∀ l, T f (T f l) = l) ∧ Perm.sign (T f) = -1 ∧
        ∀ l, T f l ≠ l → l ∈ inc A f (pt (shared A f)) := fun f hf => htr _ (pt_mem hf)
    have hsh : ∀ f, (shared A f).Nonempty → shared A (sw f) = shared A f := fun f hf =>
      tails_shared (key f hf).2.2
    have hT : ∀ f, (shared A f).Nonempty → T (sw f) = T f := by
      intro f hf
      change tr (inc A (sw f) (pt (shared A (sw f)))) = tr (inc A f (pt (shared A f)))
      rw [hsh f hf]
      exact congrArg tr (tails_left (key f hf).2.2 (Or.inl rfl))
    refine sum_involution (fun c _ => ⟨c.1 * T c.2, sw c.2⟩) ?_ ?_ ?_ ?_
    · intro c hc
      have hf := (mem_filter.1 hc).2
      simp [(key _ hf).2.1]
    · intro c hc _ h
      have hf := (mem_filter.1 hc).2
      have h' : c.1 * T c.2 = c.1 := congrArg Sigma.fst h
      have h'' := (key _ hf).2.1
      rw [mul_eq_left.1 h'] at h''
      simp at h''
    · intro c hc
      obtain ⟨hc, hf⟩ := mem_filter.1 hc
      rw [hC] at hc
      refine mem_filter.2 ⟨(hC _).2 fun i => (hP _ _ _).2 ⟨?_, fun z hz => ?_⟩, ?_⟩
      · exact (tails_fin (key _ hf).2.2 i).trans ((hP _ _ _).1 (hc (T c.2 i))).1
      · obtain ⟨m, hm⟩ := tails_mem (key _ hf).2.2 hz
        exact ((hP _ _ _).1 (hc m)).2 z hm
      · change (shared A (sw c.2)).Nonempty
        rw [hsh _ hf]; exact hf
    · rintro ⟨σ, f⟩ hc
      have hf : (shared A f).Nonempty := (mem_filter.1 hc).2
      have e1 : σ * T f * T (sw f) = σ := by
        rw [hT f hf, mul_assoc, show T f * T f = 1 from Perm.ext (key f hf).1, mul_one]
      have e2 : sw (sw f) = f := by
        change tails A (pt (shared A (sw f))) (T (sw f)) (sw f) = f
        rw [hsh f hf, hT f hf]
        exact tails_tails (key f hf).2.2 (key f hf).1
      simp only [e1, e2]
  -- the others have identity permutation
  have h3 : ∀ c ∈ C, ¬ (shared A c.2).Nonempty → c.1 = 1 := by
    intro c hc hn
    rw [hC] at hc
    refine (Perm.monotone_iff c.1).1 fun i j hij => ?_
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    by_contra hlt
    have hlt := Fin.lt_def.1 (not_le.1 hlt)
    have hij' := Fin.lt_def.1 hij
    obtain ⟨z, hz, hz'⟩ := cross_aux _ (c.2 i) (c.2 j) (A i) (A j) _ _ le_rfl
      ((hP _ _ _).1 (hc i)).1 ((hP _ _ _).1 (hc j)).1 (by omega)
      (by simp only [A]; omega) (by simp only [A]; omega) (by simp only [A]; omega)
      (by simp only [A]; omega)
    exact hn ⟨z, i, hz, j, hz', hij.ne⟩
  have h4 : Families n k =
      ↑({f ∈ Fintype.piFinset fun i => Pth i i | ¬ (shared A f).Nonempty} : Finset _) := by
    ext f
    simp only [Families, Set.mem_ofPred_eq, coe_filter, Fintype.mem_piFinset]
    refine and_congr (forall_congr' fun i => ?_) ?_
    · rw [hP, isPath_iff]
      simp only [A, B, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    · constructor
      · rintro h ⟨z, i, hi, j, hj, hij⟩
        exact h i j hij hi hj
      · intro h i j hij z hi hj
        exact h ⟨z, i, hi, j, hj, hij⟩
  rw [h1, ← sum_filter_add_sum_filter_not C (fun c => (shared A c.2).Nonempty), h2, zero_add,
    tilingCount, h4, Set.ncard_coe_finset]
  rw [sum_congr rfl fun c hc => by
    rw [h3 c (mem_filter.1 hc).1 (mem_filter.1 hc).2, Perm.sign_one, Units.val_one]]
  rw [sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  refine card_bij (fun f _ => ⟨1, f⟩) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hf, hs⟩ := mem_filter.1 hf
    exact mem_filter.2 ⟨(hC _).2 fun i => Fintype.mem_piFinset.1 hf i, hs⟩
  · intro f _ g _ h
    simpa using h
  · rintro ⟨σ, f⟩ hc
    obtain ⟨hc, hs⟩ := mem_filter.1 hc
    obtain rfl : σ = 1 := h3 _ hc hs
    exact ⟨f, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => (hC _).1 hc i, hs⟩, rfl⟩

end DW

