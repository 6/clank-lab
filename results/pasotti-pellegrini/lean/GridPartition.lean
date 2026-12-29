import GridPerimeter
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Counting the slots

A point remembers its unique cell on forgetting the signs. Restricting to
an axis set A is injective on points supported inside A. This upper bound
on the number of slots in A suffices for the first Hall argument.
-/

namespace GridParity
open Finset
variable {I : Type*} [DecidableEq I] [Fintype I] {b : I → ℕ}

def forget (x : Point b) : Cell b := fun i => (x i).map Prod.fst

def center (b : I → ℕ) : Point b := fun _ => none
def central (b : I → ℕ) : Cell b := fun _ => none
def pile (b : I → ℕ) : Multiset (Cell b) := (univ.erase (central b)).val

omit [DecidableEq I] in
@[simp] lemma support_central : support (central b) = ∅ := by
  ext
  simp [support, central]

omit [Fintype I] in
@[simp] lemma forget_vertex (c : Cell b) (t : Finset I) : forget (vertex c t) = c := by
  funext i
  cases hc : c i <;> simp [forget, vertex, hc]

lemma vertices_nodup (c : Cell b) : (vertices c).Nodup := by
  refine Multiset.Nodup.map_on ?_ (nodup _)
  intro x hx y hy he
  have hx' : x ⊆ support c := mem_powerset.mp hx
  have hy' : y ⊆ support c := mem_powerset.mp hy
  ext i
  have hi := congrFun he i
  cases hc : c i with
  | none =>
    have h : i ∉ support c := by simp [support, hc]
    exact iff_of_false (fun hs => h (hx' hs)) (fun hs => h (hy' hs))
  | some a =>
    by_cases h : i ∈ x <;> by_cases k : i ∈ y <;> simp [vertex, hc, h, k] at hi ⊢

lemma mem_vertices (x : Point b) (c : Cell b) : x ∈ vertices c ↔ forget x = c := by
  constructor
  · intro hx
    obtain ⟨s, _, rfl⟩ := Multiset.mem_map.mp hx
    exact forget_vertex c s
  rintro rfl
  let t := univ.filter fun i => ∃ a, x i = some (a,true)
  have sub : t ⊆ support (forget x) := by
    intro i hi
    obtain ⟨a, ha⟩ := (mem_filter.mp hi).2
    simp [support, forget, ha]
  refine Multiset.mem_map.mpr ⟨t, mem_powerset.mpr sub, ?_⟩
  funext i
  cases hx : x i with
  | none => simp [vertex, forget, hx]
  | some p =>
    obtain ⟨a, _ | _⟩ := p <;> simp [vertex, forget, hx, t]

lemma all_vertices :
    (univ : Finset (Cell b)).val.bind vertices = (univ : Finset (Point b)).val := by
  ext x
  rw [Multiset.count_bind, Multiset.count_eq_one_of_mem (nodup _) (mem_univ _)]
  change (∑ c : Cell b, Multiset.count x (vertices c)) = 1
  rw [sum_eq_single (forget x)]
  · exact Multiset.count_eq_one_of_mem (vertices_nodup _) ((mem_vertices x _).mpr rfl)
  · intro c _ hc
    exact Multiset.count_eq_zero.mpr (fun hm => hc ((mem_vertices x c).mp hm).symm)
  · simp

lemma partition_points :
    center b ::ₘ (pile b).bind vertices = (univ : Finset (Point b)).val := by
  have he : central b ::ₘ pile b = univ.val := by
    rw [pile, erase_val]
    exact Multiset.cons_erase (mem_univ _)
  have hc : vertices (central b) = {center b} := by
    rw [vertices, support_central, powerset_empty, singleton_val, Multiset.map_singleton]
    rfl
  rw [← all_vertices, ← he, Multiset.cons_bind, hc, Multiset.singleton_add]

lemma mem_pile (c : Cell b) : c ∈ pile b ↔ (support c).Nonempty := by
  simp only [pile, mem_val, mem_erase, mem_univ, and_true]
  constructor
  · intro h
    by_contra hn
    apply h
    funext i
    by_contra hi
    exact hn ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  · rintro h rfl
    simp at h

def inside (A : Finset I) (x : Point b) : Prop := support (forget x) ⊆ A

instance insideDec (A : Finset I) : DecidablePred (inside (b := b) A) :=
  fun x => inferInstanceAs (Decidable (support (forget x) ⊆ A))

omit [DecidableEq I] [Fintype I] in
lemma cell_slots (s : Finset I) (hne : s.Nonempty) :
    2 * (slots (credit s) (units s)).card = 2 ^ s.card ∧
    ∀ t ∈ slots (credit s) (units s), t = s := by
  have hp := card_pos.mpr hne
  by_cases ho : s.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp ho
    simp [slots, credit, units]
  have h₂ : 2 ≤ s.card := by omega
  simp only [slots, credit, units, ite_eq_right ho, ite_eq_left h₂, Multiset.map_zero,
    zero_add, Multiset.card_add, Multiset.card_replicate]
  constructor
  · conv_rhs => rw [show s.card = s.card - 2 + 2 by omega, pow_add]
    omega
  · simp only [Multiset.mem_add, Multiset.mem_replicate]
    tauto

lemma filter_cell (c : Cell b) (hne : (support c).Nonempty) (A : Finset I) :
    2 * ((slots (credit (support c)) (units (support c))).filter (· ⊆ A)).card =
      ((vertices c).filter (inside A)).card := by
  obtain ⟨hc, hs⟩ := cell_slots (support c) hne
  by_cases hA : support c ⊆ A
  · rw [Multiset.filter_eq_self.mpr (fun t ht => hs t ht ▸ hA),
      (Multiset.filter_eq_self (p := inside (b := b) A)).mpr (fun x hx => show support (forget x) ⊆ A by
        rw [(mem_vertices x c).mp hx]; exact hA), hc, vertices, Multiset.card_map]
    exact (card_powerset _).symm
  · rw [Multiset.filter_eq_nil.mpr (fun t ht => by rw [hs t ht]; exact hA),
      (Multiset.filter_eq_nil (p := inside (b := b) A)).mpr (fun x hx => show ¬ support (forget x) ⊆ A by
        rw [(mem_vertices x c).mp hx]; exact hA)]
    simp

lemma slot_count (A : Finset I) :
    2 * ((slots (credits (pile b)) (stock (pile b))).filter (· ⊆ A)).card + 1 =
      ((univ : Finset (Point b)).filter (inside A)).card := by
  have hc : inside A (center b) := by
    change support (central b) ⊆ A
    simp
  rw [Finset.card, filter_val, ← partition_points, Multiset.filter_cons_of_pos _ hc,
    Multiset.card_cons]
  congr 1
  suffices H : ∀ p : Multiset (Cell b), (∀ c ∈ p, (support c).Nonempty) →
      2 * ((slots (credits p) (stock p)).filter (· ⊆ A)).card =
        ((p.bind vertices).filter (inside A)).card from H _ fun c => (mem_pile c).mp
  intro p hp
  induction p using Multiset.induction_on with
  | empty => simp [slots, credits, stock]
  | @cons c p ih =>
    have h₁ := filter_cell c (hp c (by simp)) A
    have h₂ := ih (fun x hx => hp x (by simp [hx]))
    simp only [slots, credits, stock, Multiset.cons_bind, Multiset.map_add,
      Multiset.filter_add, Multiset.card_add] at h₁ h₂ ⊢
    omega

lemma slot_bound (A : Finset I) :
    2 * ((slots (credits (pile b)) (stock (pile b))).filter (· ⊆ A)).card + 1 ≤
      ∏ i ∈ A, (b i * 2 + 1) := by
  rw [slot_count]
  let T := ∀ i : A, Option (Fin (b i) × Bool)
  have hc : Fintype.card T = ∏ i ∈ A, (b i * 2 + 1) := by
    simp [T, Fintype.card_pi, Fintype.card_option, Fintype.card_prod]
    exact prod_attach A (fun i => b i * 2 + 1)
  rw [← hc, ← card_univ]
  refine card_le_card_of_injOn (fun x (i : A) => x i) (fun _ _ => mem_univ _) ?_
  intro x hx y hy he
  funext i
  by_cases hi : i ∈ A
  · exact congrFun he ⟨i, hi⟩
  have hz (z : Point b) (hz : inside A z) : z i = none := by
    by_contra h
    exact hi (hz (by simp [support, forget, h]))
  exact (hz x (mem_filter.mp hx).2).trans (hz y (mem_filter.mp hy).2).symm

lemma slot_total :
    2 * (slots (credits (pile b)) (stock (pile b))).card + 1 =
      ∏ i, (b i * 2 + 1) := by
  have h := slot_count (b := b) univ
  have ha : (univ : Finset (Point b)).filter (inside univ) = univ :=
    Finset.filter_true_of_mem fun _ _ => subset_univ _
  rw [ha] at h
  simpa [Point, Fintype.card_pi, Fintype.card_option, Fintype.card_prod] using h

variable [∀ i, NeZero (b i)]

theorem grid {Y : Type*} (binary : Binary I) (ok : I → Y → Prop) [DecidableRel ok]
    (v : Multiset Y) (ht : 2 * v.card + 1 = ∏ i, (b i * 2 + 1))
    (hh : ∀ A : Finset I, (∏ i ∈ A, (b i * 2 + 1)) ≤
      2 * (v.filter fun y => ∃ i ∈ A, ok i y).card + 1) :
    ∃ m, Multiset.Rel ok m v ∧ Matching axis ((pile b).bind vertices) m := by
  have hav (O : Finset I) : Available (pile b) O := by
    constructor
    · intro i _
      simp [mem_pile, support_base]
    · intro i _ j _ _
      simp [mem_pile, support_base]
  have hs : ∀ i j, i ≠ j → ({i,j} : Finset I) ∈ stock (pile b) := by
    intro i j h
    refine Multiset.mem_bind.mpr ⟨base b {i,j},
      (hav univ).2 _ (mem_univ _) _ (mem_univ _) h, ?_⟩
    simp [support_base, units, h, Multiset.mem_replicate]
  obtain ⟨m, hr, hm⟩ := assign ok (credits (pile b)) (u := stock (pile b)) (v := v)
    (by have := slot_total (b := b); omega)
    (fun A => by have := hh A; have := slot_bound (b := b) A; omega) hs
  exact ⟨_, hr, materialize binary hm _ (hav _) (fun c => (mem_pile c).mp) rfl⟩

#print axioms grid
end GridParity
