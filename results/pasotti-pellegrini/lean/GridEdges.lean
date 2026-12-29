import GridExchange
import Mathlib.Data.Fintype.Sum

/-!
Section 1 of the odd-grid argument. The input is a disjoint collection of
labelled, oriented edges. Only divisibility of each oriented difference is
required. We locate the missing vertex, apply the simultaneous substitutions
of GridExchange, then translate the remaining hole to zero.
-/

namespace BacherPrimePower

/-- Insert the given edges, tracking both the uncovered vertices and both
copies of each length. This also accounts for repeated lengths. -/
private lemma grid_partial {n : ℕ} (x y : Fin n → ZMod (2 * n + 1))
    (hinj : Function.Injective (Sum.elim x y)) (s : List (Fin n)) (hn : s.Nodup) :
    ∃ μ : Equiv.Perm (ZMod (2 * n + 1)), μ * μ = 1 ∧
      (∀ z, μ z = z ↔ ∀ i ∈ s, z ≠ x i ∧ z ≠ y i) ∧
      doubleLengths (2 * n + 1) μ =
        (s.map (fun i => zmodDist (2 * n + 1) (x i) (y i)) : Multiset ℕ) +
        (s.map (fun i => zmodDist (2 * n + 1) (x i) (y i)) : Multiset ℕ) := by
  have hxx : Function.Injective x := fun i j h =>
    Sum.inl.inj (hinj (show Sum.elim x y (.inl i) = Sum.elim x y (.inl j) from h))
  have hyy : Function.Injective y := fun i j h =>
    Sum.inr.inj (hinj (show Sum.elim x y (.inr i) = Sum.elim x y (.inr j) from h))
  have hxy (i j : Fin n) : x i ≠ y j :=
    hinj.ne (show (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr j by simp)
  induction s with
  | nil => exact ⟨1, by simp, by simp, by simp [doubleLengths]⟩
  | cons i s ih =>
    obtain ⟨hnot, ht⟩ := List.nodup_cons.mp hn
    obtain ⟨μ, hμ, hfix, hlen⟩ := ih ht
    have hx : μ (x i) = x i := (hfix _).mpr fun j hj =>
      ⟨hxx.ne (fun he => hnot (he.symm ▸ hj)), hxy i j⟩
    have hy : μ (y i) = y i := (hfix _).mpr fun j hj =>
      ⟨(hxy j i).symm, hyy.ne (fun he => hnot (he.symm ▸ hj))⟩
    obtain ⟨hinv, hdbl, hfix'⟩ := add_edge_perm μ hμ (hxy i i) hx hy
    refine ⟨μ * Equiv.swap (x i) (y i), hinv, ?_, ?_⟩
    · intro z
      rw [hfix', hfix]
      simp [and_assoc]
    · rw [hdbl, hlen]
      simp only [List.map_cons, ← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]

/-- The full input covers all but a single vertex. No assumption on the hole. -/
private lemma grid_hole {n : ℕ} (x y : Fin n → ZMod (2 * n + 1))
    (hinj : Function.Injective (Sum.elim x y)) :
    ∃ a, ∀ z, (∀ i ∈ List.finRange n, z ≠ x i ∧ z ≠ y i) ↔ z = a := by
  let e : (Fin n ⊕ Fin n) ↪ ZMod (2 * n + 1) := ⟨Sum.elim x y, hinj⟩
  have hc : ((Finset.univ.map e)ᶜ).card = 1 := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, ZMod.card]
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  refine ⟨a, ?_⟩
  intro z
  rw [← Finset.mem_singleton, ← ha, Finset.mem_compl, Finset.mem_map]
  constructor
  · intro h
    rintro ⟨i | i, _, he⟩
    · exact (h i (List.mem_finRange i)).1 he.symm
    · exact (h i (List.mem_finRange i)).2 he.symm
  · intro h i _
    exact ⟨fun hz => h ⟨.inl i, Finset.mem_univ _, hz.symm⟩,
      fun hz => h ⟨.inr i, Finset.mem_univ _, hz.symm⟩⟩

/-- Either orientation gives the same divisibility test. -/
private lemma grid_gcd {v d : ℕ} [NeZero v] (x y : ZMod v)
    (h : Nat.gcd d v ∣ (y - x).val) : Nat.gcd d v ∣ zmodDist v x y := by
  by_cases he : y - x = 0
  · rw [sub_eq_zero.mp he]
    simp [zmodDist]
  have hrev : Nat.gcd d v ∣ (x - y).val := by
    have : NeZero (y - x) := ⟨he⟩
    rw [← neg_sub y x, ZMod.val_neg_of_ne_zero (y - x)]
    exact Nat.dvd_sub (Nat.gcd_dvd_right ..) h
  unfold zmodDist
  rcases min_cases (x - y).val (y - x).val with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e]
    exact hrev
  · rw [e]
    exact h

/-- An oriented difference ±d has cyclic length d in the given range. -/
private lemma grid_cyclic {n a b d : ℕ}
    (ha : a < 2*n+1) (hb : b < 2*n+1) (hd : 1 ≤ d ∧ d ≤ n)
    (h : (b : ZMod (2*n+1)) = (a : ZMod (2*n+1)) + d ∨
         (a : ZMod (2*n+1)) = (b : ZMod (2*n+1)) + d) :
    let diff := if a ≤ b then b - a else a - b
    min diff (2*n+1 - diff) = d := by
  let v := 2*n+1
  have step {x y : ℕ} (hx : x < v) (hy : y < v)
      (he : (y : ZMod v) = (x : ZMod v) + d) : y = x + d ∨ y + v = x + d := by
    have he' := congrArg ZMod.val he
    rw [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy] at he'
    by_cases hs : x + d < v
    · rw [Nat.mod_eq_of_lt hs] at he'
      exact .inl he'
    · rw [Nat.mod_eq_sub_mod (by omega : v ≤ x+d),
          Nat.mod_eq_of_lt (by omega : x+d-v < v)] at he'
      omega
  dsimp only
  rcases h with h | h
  · have := step ha hb h
    split <;> omega
  · have := step hb ha h
    split <;> omega

/-- The grid supplies only residues. All endpoints are distinct, but the
requested and actual distances may repeat. Exchange lengths, recover the labels and
put the unused seat at zero. -/
theorem grid_edges {n : ℕ} (L : Fin n → ℕ)
    (hr : ∀ i, 1 ≤ L i ∧ L i ≤ n)
    (x y : Fin n → ZMod (2 * n + 1))
    (hinj : Function.Injective (Sum.elim x y))
    (hcong : ∀ i, Nat.gcd (L i) (2 * n + 1) ∣ (y i - x i).val) :
    ∃ pairs : Fin n → Fin (2 * n) × Fin (2 * n),
      Function.Injective (fun s : Fin n ⊕ Fin n =>
        Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) s) ∧
      ∀ j : Fin n,
        let a : ℕ := (pairs j).1.succ.1
        let b : ℕ := (pairs j).2.succ.1
        let diff : ℕ := if a ≤ b then b - a else a - b
        min diff (2 * n + 1 - diff) = L j := by
  let v := 2 * n + 1
  let old (i : Fin n) := zmodDist v (x i) (y i)
  have good (s : List (Fin n)) : List.Forall₂
      (fun a d => 1 ≤ d ∧ d ≤ n ∧ Nat.gcd d v ∣ a) (s.map old) (s.map L) := by
    induction s with
    | nil => exact .nil
    | cons i _ ih => exact .cons ⟨(hr i).1, (hr i).2, grid_gcd _ _ (hcong i)⟩ ih
  obtain ⟨μ, hμ, hfix, hlen⟩ := grid_partial x y hinj (List.finRange n) (List.nodup_finRange n)
  obtain ⟨a, ha⟩ := grid_hole x y hinj
  obtain ⟨h, ν, hν, hhole, hl⟩ := grid_exchange (good (List.finRange n)) μ a 0 hμ
    (fun z => (hfix z).trans (ha z)) (by rw [add_zero]; exact hlen)
  -- Substitutions may move the hole. Conjugate the final matching only.
  let σ := translatePerm v (-h) * ν * translatePerm v (-(-h))
  have hσ (z) : σ z = ν (z + h) - h := by
    simp [σ, translatePerm, Equiv.Perm.mul_apply, sub_eq_add_neg]
  have hinv : σ * σ = 1 := by
    ext z
    change σ (σ z) = z
    rw [hσ, hσ, sub_add_cancel]
    have h2 := Equiv.Perm.congr_fun hν (z + h)
    change ν (ν (z + h)) = z + h at h2
    rw [h2, add_sub_cancel_right]
  have hzero (z) : σ z = z ↔ z = 0 := by
    rw [hσ, sub_eq_iff_eq_add, hhole]
    simp
  have hdbl : doubleLengths v σ = (List.ofFn L : Multiset ℕ) + (List.ofFn L : Multiset ℕ) := by
    rw [doubleLengths_translate v (-h) ν, hl, add_zero, List.ofFn_eq_map]
  obtain ⟨pairs, hdisj, hdiff⟩ := exists_pairs_of_near1Factor L hr σ hinv hzero hdbl
  exact ⟨pairs, hdisj, fun j =>
    grid_cyclic (pairs j).1.succ.isLt (pairs j).2.succ.isLt (hr j) (hdiff j)⟩

#print axioms grid_edges

end BacherPrimePower
