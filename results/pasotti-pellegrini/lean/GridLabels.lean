import GridDigits

/-!
# The divisor condition gives all Hall bounds

Use indices as labels, so equal requests continue to have distinct witnesses.
The maps at the end provide the input of the insertion theorem.
-/
namespace GridParity
open Finset

namespace Layout
variable {v n : ℕ} (g : Layout v)

lemma enough (hv : v = 2*n+1) (L : Fin n → ℕ)
    (hadm : ∀ d : ℕ, d ∣ v → (univ.filter fun j => d ∣ L j).card ≤ (v - d) / 2)
    (A : Finset g.I) :
    (∏ i ∈ A, (g.b i * 2 + 1)) ≤
      2 * (univ.filter fun j => ∃ i ∈ A, Nat.gcd (L j) v ∣ g.step i).card + 1 := by
  let d := ∏ i ∈ A, (g.b i * 2 + 1)
  have hd : d ∣ v := (prod_dvd_prod_of_subset A univ (fun i => g.b i * 2 + 1)
    (subset_univ A)).trans (dvd_of_eq g.total)
  let P (j : Fin n) := ∃ i ∈ A, Nat.gcd (L j) v ∣ g.step i
  have hbad : (univ.filter fun j => ¬ P j).card ≤ (v - d) / 2 := by
    refine le_trans (card_le_card ?_) (hadm d hd)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, g.avoid A (L j)
      (fun i hi h => (mem_filter.mp hj).2 ⟨i, hi, h⟩)⟩
  have h := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ, Fintype.card_fin] at h
  have hd' := Nat.le_of_dvd (by omega : 0 < v) hd
  change d ≤ 2 * (univ.filter P).card + 1
  omega

lemma congruent [NeZero v] {i : g.I} {x y : Point g.b} {d : ℕ}
    (hd : Nat.gcd d v ∣ g.step i) (h : axis i x y) :
    Nat.gcd d v ∣ ((g.code y : ZMod v) - g.code x).val := by
  let f := ZMod.castHom (Nat.gcd_dvd_right d v) (ZMod (Nat.gcd d v))
  have hf (z : ZMod v) : f z = z.val := ZMod.cast_eq_val z
  rw [← ZMod.natCast_eq_zero_iff, ← hf, map_sub, map_natCast, map_natCast, sub_eq_zero]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((g.along i x y h).of_dvd hd).symm

end Layout

lemma label_edges {I J X : Type*} [DecidableEq J] [Nonempty X]
    {r : I → J → Prop} {s : I → X → Prop}
    {m : Multiset I} {t : Multiset J} {u : Multiset X}
    (h : Multiset.Rel r m t) (he : Multiset.Rel s m u) (hn : t.Nodup) :
    ∃ f : J → X, u = t.map f ∧ ∀ j ∈ t, ∃ i, r i j ∧ s i (f j) := by
  induction h generalizing u with
  | zero => exact ⟨Classical.arbitrary _, Multiset.rel_zero_left.mp he, by simp⟩
  | @cons i j m t hij _ ih =>
    obtain ⟨x, w, hix, hw, rfl⟩ := Multiset.rel_cons_left.mp he
    obtain ⟨f, rfl, hf⟩ := ih hw hn.of_cons
    let F := Function.update f j x
    have hF (k) (hk : k ∈ t) : F k = f k := by
      have hne : k ≠ j := by rintro rfl; exact (Multiset.nodup_cons.mp hn).1 hk
      exact Function.update_of_ne hne _ _
    refine ⟨F, ?_, ?_⟩
    · rw [Multiset.map_cons, show F j = x from Function.update_self _ _ _,
        Multiset.map_congr rfl hF]
    intro k hk
    rcases Multiset.mem_cons.mp hk with rfl | ht
    · exact ⟨i, hij, by simpa [F] using hix⟩
    · rw [hF k ht]
      exact hf k ht

lemma distinct_ends {X J : Type*} [Fintype J] {e : J → X × X}
    (h : (((univ : Finset J).val.map e).map Prod.fst +
      (univ.val.map e).map Prod.snd).Nodup) :
    Function.Injective (Sum.elim (Prod.fst ∘ e) (Prod.snd ∘ e)) := by
  let f := Sum.elim (Prod.fst ∘ e) (Prod.snd ∘ e)
  have hn : ((univ : Finset (J ⊕ J)).val.map f).Nodup := by
    rw [← univ_disjSum_univ]
    change ((univ.val.map (@Sum.inl J J) + univ.val.map (@Sum.inr J J)).map f).Nodup
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
    rw [Multiset.map_map, Multiset.map_map] at h
    exact h
  exact fun x y => (Multiset.nodup_map_iff_inj_on (nodup _)).mp hn x (mem_univ _)
    y (mem_univ _)


theorem labelled_grid {n : ℕ} (binary : ∀ (I : Type) [DecidableEq I] [Fintype I], Binary I)
    (L : Fin n → ℕ)
    (hadm : ∀ d : ℕ, d ∣ 2*n+1 →
      (univ.filter fun j => d ∣ L j).card ≤ (2*n+1 - d) / 2) :
    ∃ x y : Fin n → ZMod (2*n+1), Function.Injective (Sum.elim x y) ∧
      ∀ j, Nat.gcd (L j) (2*n+1) ∣ (y j - x j).val := by
  obtain ⟨g⟩ := Layout.exists_of_odd (2*n+1) ⟨n, rfl⟩
  let ok (i : g.I) (j : Fin n) := Nat.gcd (L j) (2*n+1) ∣ g.step i
  have ht : 2 * (univ : Finset (Fin n)).val.card + 1 = ∏ i, (g.b i * 2 + 1) := by
    rw [g.total]
    simp
  obtain ⟨m, hr, E, hv, he⟩ := grid (binary g.I) ok univ.val ht
    (fun A => g.enough rfl L hadm A)
  have hn : (E.map Prod.fst + E.map Prod.snd).Nodup := by
    have h := (univ : Finset (Point g.b)).nodup
    rw [← partition_points, hv] at h
    exact h.of_cons
  have : Nonempty (Point g.b × Point g.b) := ⟨center _, center _⟩
  obtain ⟨e,rfl,hl⟩ := label_edges hr he (nodup _)
  let c (z : Point g.b) := (g.code z : ZMod (2*n+1))
  have hc : Function.Injective c :=
    fun x y h => g.unique x y ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
  refine ⟨fun j => c (e j).1, fun j => c (e j).2, ?_, ?_⟩
  · intro x y h
    apply distinct_ends hn
    apply hc
    cases x <;> cases y <;> exact h
  intro j
  obtain ⟨i,hij,h⟩ := hl j (by simp)
  exact g.congruent hij h

#print axioms labelled_grid
end GridParity
