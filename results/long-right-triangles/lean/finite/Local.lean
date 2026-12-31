import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Data.Fintype.Basic

/-! Finite dependence and compactness for finite alphabets.
    Each constraint may read a different finite set of coordinates. -/
open Filter

namespace Graham
/-- Compactness for a finite alphabet. -/
theorem compact_labels {X A J : Type} [Finite A] (P : J → (X → A) → Prop)
    (locality : ∀ j, ∃ s : Finset X, ∀ a b, (∀ x ∈ s, a x = b x) → P j a → P j b)
    (sat : ∀ t : Finset J, ∃ a, ∀ j ∈ t, P j a) : ∃ b, ∀ j, P j b := by
  classical
  choose a ha using sat
  let u := Ultrafilter.of (atTop : Filter (Finset J))
  have limit (x : X) : ∃ c, ∀ᶠ t in u, a t x = c :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun t => ⟨a t x,rfl⟩)
  choose b hb using limit
  refine ⟨b, fun j => ?_⟩
  obtain ⟨s,hs⟩ := locality j
  have agree : ∀ᶠ t in u, ∀ x ∈ s, a t x = b x :=
    (eventually_all_finset s).mpr fun x _ => hb x
  have mem : ∀ᶠ t : Finset J in u, j ∈ t :=
    (eventually_ge_atTop ({j} : Finset J)).filter_mono (Ultrafilter.of_le _) |>.mono
      fun _ h => h (Finset.mem_singleton_self _)
  obtain ⟨t,ht,hj⟩ := (agree.and mem).exists
  exact hs (a t) b ht (ha t j hj)

/-- A fixed family of placements in E forcing a hit
has a finite forcing set of sites. No effectiveness is asserted. -/
theorem finite_forcing {E J : Type} (x y z : J → E)
    (force : ∀ c : E → Fin 3, ∃ j, c (x j) = c (y j) ∧ c (x j) = c (z j)) :
    ∃ s : Finset E, ∀ c : E → Fin 3, ∃ j, x j ∈ s ∧ y j ∈ s ∧ z j ∈ s ∧
      c (x j) = c (y j) ∧ c (x j) = c (z j) := by
  classical
  by_contra! h
  let P (j : J) (c : E → Fin 3) := ¬ (c (x j) = c (y j) ∧ c (x j) = c (z j))
  have localP : ∀ j, ∃ s : Finset E, ∀ a b, (∀ i ∈ s, a i = b i) → P j a → P j b := by
    intro j
    refine ⟨{x j,y j,z j}, ?_⟩
    intro a b e
    simp only [P, e (x j) (by simp), e (y j) (by simp), e (z j) (by simp), imp_self]
  have sat (t : Finset J) : ∃ a, ∀ j ∈ t, P j a := by
    obtain ⟨a,ha⟩ := h (t.image x ∪ t.image y ∪ t.image z)
    refine ⟨a, fun j hj eq => ha j ?_ ?_ ?_ eq.1 eq.2⟩ <;> simp [Finset.mem_image] <;> grind
  obtain ⟨a,ha⟩ := compact_labels P localP sat
  obtain ⟨j,hj⟩ := force a
  exact ha j hj

/-- Pair selection. An iterated ultrafilter-large
predicate holds on all increasing pairs of an infinite subpool. -/
theorem pool {P : ℕ → ℕ → Prop}
    (hp : ∀ᶠ m in hyperfilter ℕ, ∀ᶠ n in hyperfilter ℕ, P m n) :
    ∃ s : Set ℕ, s.Infinite ∧ ∀ m ∈ s, ∀ n ∈ s, m < n → P m n := by
  obtain ⟨f,_,h⟩ := exists_seq_of_forall_finset_exists
    (fun m => ∀ᶠ n in hyperfilter ℕ, P m n) (fun m n => m < n ∧ P m n) (by
      intro t ht
      have r : ∀ᶠ n in hyperfilter ℕ, ∀ m ∈ t, m < n ∧ P m n :=
        (eventually_all_finset t).mpr fun m hm =>
          ((eventually_gt_atTop m).filter_mono Nat.hyperfilter_le_atTop).and (ht m hm)
      exact (hp.and r).exists)
  have inc : StrictMono f := fun _ _ e => (h _ _ e).1
  refine ⟨Set.range f, Set.infinite_range_of_injective inc.injective, ?_⟩
  rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ lt
  exact (h m n (inc.lt_iff_lt.mp lt)).2

#print axioms finite_forcing
#print axioms pool
end Graham
