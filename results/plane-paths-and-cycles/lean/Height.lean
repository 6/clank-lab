import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace TwoAnchors
open Finset
variable {α : Type} [LinearOrder α] {S : Finset α}

def Homogeneous (S : Finset α) (R : α → α → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → R x y

def OrderedOn (S : Finset α) (R : α → α → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → R x y → R y z → R x z

def Bounded (S : Finset α) (R : α → α → Prop) (n : ℕ) : Prop :=
  ∀ T ⊆ S, Homogeneous T R → T.card ≤ n

def EndsBefore (S : Finset α) (R : α → α → Prop) (x : α) (T : Finset α) : Prop :=
  T ⊆ S ∧ Homogeneous T R ∧ ∀ y ∈ T, y < x ∧ R y x

theorem EndsBefore.extend {R : α → α → Prop} {T : Finset α} {x : α}
    (h : EndsBefore S R x T) : Homogeneous (insert x T) R := by
  intro i hi j hj hij
  rcases mem_insert.mp hi with rfl | hiT
  · rcases mem_insert.mp hj with rfl | hj
    · exact (lt_irrefl _ hij).elim
    · exact (not_lt.mpr (h.2.2 j hj).1.le hij).elim
  rcases mem_insert.mp hj with rfl | hjT
  · exact (h.2.2 i hiT).2
  exact h.2.1 i hiT j hjT hij

theorem height_partition {R : α → α → Prop} {H K : ℕ}
    (tr : OrderedOn S R) (hc : Bounded S R H)
    (hi : Bounded S (fun x y => ¬ R x y) K) : S.card ≤ K * H := by
  classical
  have best : ∀ x, ∃ T : Finset α, EndsBefore S R x T ∧
      ∀ U, EndsBefore S R x U → U.card ≤ T.card := by
    intro x
    let F := S.powerset.filter (EndsBefore S R x)
    have hem : ∅ ∈ F := by
      simp [F, EndsBefore, Homogeneous]
    obtain ⟨T, hT, hmax⟩ := exists_max_image F Finset.card ⟨∅, hem⟩
    exact ⟨T, (mem_filter.mp hT).2, fun U hu =>
      hmax U (mem_filter.mpr ⟨mem_powerset.mpr hu.1, hu⟩)⟩
  choose T ht hm using best
  have new (x : α) : x ∉ T x := fun hx => lt_irrefl _ ((ht x).2.2 x hx).1
  let f := fun x => (T x).card
  have maps (x) (hx : x ∈ S) : f x ∈ range H := by
    have h := hc (insert x (T x)) (insert_subset hx (ht x).1) (ht x).extend
    rw [card_insert_of_notMem (new x)] at h
    exact mem_range.mpr h
  have growth (x y) (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) (hr : R x y) :
      f x < f y := by
    have hE : EndsBefore S R y (insert x (T x)) := by
      refine ⟨insert_subset hx (ht x).1, (ht x).extend, ?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨hxy, hr⟩
      obtain ⟨h₁, h₂⟩ := (ht x).2.2 i hi
      exact ⟨h₁.trans hxy, tr i ((ht x).1 hi) x hx y hy h₁ hxy h₂ hr⟩
    have h := hm y _ hE
    rw [card_insert_of_notMem (new x)] at h
    exact h
  rw [← card_range H]
  apply card_le_mul_card_image_of_maps_to maps
  intro b _
  apply hi _ (filter_subset _ _)
  intro i hi' j hj' hij hr
  obtain ⟨hs, he⟩ := mem_filter.mp hi'
  obtain ⟨ht', he'⟩ := mem_filter.mp hj'
  exact (growth i j hs ht' hij hr).ne (he.trans he'.symm)

theorem OrderedOn.subset {R : α → α → Prop} {T : Finset α}
    (h : OrderedOn S R) (hs : T ⊆ S) : OrderedOn T R :=
  fun x hx y hy z hz => h x (hs hx) y (hs hy) z (hs hz)

theorem Bounded.subset {R : α → α → Prop} {T : Finset α} {n : ℕ}
    (h : Bounded S R n) (hs : T ⊆ S) : Bounded T R n :=
  fun U hu => h U (hu.trans hs)

theorem triple_partition {A M Z : α → α → Prop} {a m z c : ℕ}
    (ta : OrderedOn S A) (tm : OrderedOn S M) (tz : OrderedOn S Z)
    (ha : Bounded S A a) (hm : Bounded S M m) (hz : Bounded S Z z)
    (ho : Bounded S (fun i j => ¬A i j ∧ ¬M i j ∧ ¬Z i j) c) :
    S.card ≤ c * z * m * a := by
  apply height_partition ta ha
  intro T ht hT
  apply height_partition (tm.subset ht) (hm.subset ht)
  intro U hu hU
  apply height_partition (tz.subset (hu.trans ht)) (hz.subset (hu.trans ht))
  intro V hv hV
  apply ho V (hv.trans (hu.trans ht))
  intro i hi j hj hij
  exact ⟨hT i (hu (hv hi)) j (hu (hv hj)) hij,
    hU i (hv hi) j (hv hj) hij, hV i hi j hj hij⟩

#print axioms triple_partition
end TwoAnchors
