import StarFactsDefs
import StarGame

/-!
# (L5), (L6) and the input of section 6, for one good partner `w`
-/

namespace StarGame

open Finset
open SmallHeavy (Pos threats numThreats deg mem_threats Ends)
open StarTwins (rect starAt nbr mem_nbr)
open TestRule
open scoped Classical

set_option linter.unusedSectionVars false

variable {V S κ : Type} [Fintype V] [Fintype S] [Fintype κ] {p : Params V S} {N : ℕ} {St : ℕ → State V S}
  {u v : ℕ → V} {B : κ → Finset V} {inC : κ → Bool} {W F : Finset V} {w : V}

/-! ### Sums over the leaves -/

lemma kept_joins (i : kept u v N B w) : i.1 ∈ joins u v N w := (mem_filter.1 i.2).1

lemma kept_lt (i : kept u v N B w) : i.1 < N := (mem_joins.1 (kept_joins i)).1

lemma classOf_mem (i : kept u v N B w) : leaf u v w i ∈ B (classOf i) := (mem_filter.1 i.2).2.choose_spec

lemma classOf_eq (C : Classes B inC W F) (i : kept u v N B w) (k : κ) : classOf i = k ↔ leaf u v w i ∈ B k := by
  refine ⟨fun h => h ▸ classOf_mem i, fun h => ?_⟩
  by_contra ne
  exact disjoint_left.1 (C.disj _ _ ne) (classOf_mem i) h

/-- A sum over the leaves in one class. -/
lemma sum_class (C : Classes B inC W F) (g : ℕ → ℝ) (k : κ) : ∑ i : kept u v N B w, (if classOf i = k then g i else 0) =
    ∑ t ∈ (joins u v N w).filter (fun t => leaf u v w t ∈ B k), g t := by
  simp_rw [classOf_eq C]
  rw [sum_coe_sort (kept u v N B w) fun t => if leaf u v w t ∈ B k then g t else 0, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [kept, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, k, h.2⟩, h.2⟩⟩

/-- A sum over the leaves joined before the time `t`, class by class. -/
lemma sum_before (C : Classes B inC W F) (o : κ → ℝ) {t : ℕ} (tN : t ≤ N) :
    ∑ j : kept u v N B w, (if j.1 < t then o (classOf j) else 0) =
      ∑ k, (((joins u v t w).filter fun j => leaf u v w j ∈ B k).card : ℝ) * o k := by
  have e : ∀ j : kept u v N B w, (if j.1 < t then o (classOf j) else 0) =
      ∑ k, if classOf j = k then (if j.1 < t then o k else 0) else 0 := fun j => by
    rw [sum_ite_eq univ (classOf j), ite_eq_left (mem_univ _)]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_class C (fun j => if j < t then o k else 0) k, ← sum_filter, sum_const, nsmul_eq_mul]
  congr 3
  ext j
  simp only [mem_filter, mem_joins]
  constructor
  · rintro ⟨⟨⟨-, a⟩, b⟩, c⟩; exact ⟨⟨c, a⟩, b⟩
  · rintro ⟨⟨c, a⟩, b⟩; exact ⟨⟨⟨by omega, a⟩, b⟩, c⟩

/-- A set, cut by the classes. -/
lemma card_cut (C : Classes B inC W F) (X : Finset V) :
    (X.card : ℝ) = ∑ k, ((X ∩ B k).card : ℝ) + (X ∩ outside B).card := by
  have h1 : X = (univ.biUnion fun k => X ∩ B k) ∪ (X ∩ outside B) := by
    ext y
    simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_inter, outside, mem_filter]
    by_cases h : ∃ k, y ∈ B k
    · obtain ⟨k, hk⟩ := h
      exact ⟨fun a => .inl ⟨k, a, hk⟩, by rintro (⟨_, a, _⟩ | ⟨a, _⟩) <;> exact a⟩
    · push Not at h
      exact ⟨fun a => .inr ⟨a, h⟩, by rintro (⟨_, a, _⟩ | ⟨a, _⟩) <;> exact a⟩
  have h2 : Disjoint (univ.biUnion fun k => X ∩ B k) (X ∩ outside B) := by
    refine disjoint_left.2 fun y a b => ?_
    obtain ⟨k, -, hk⟩ := mem_biUnion.1 a
    exact (mem_filter.1 (mem_inter.1 b).2).2 k (mem_inter.1 hk).2
  conv_lhs => rw [h1]
  rw [card_union_of_disjoint h2, card_biUnion fun k _ l _ ne =>
    (C.disj k l ne).mono inter_subset_right inter_subset_right]
  push_cast; rfl

lemma card_cut_le (C : Classes B inC W F) (X : Finset V) : ∑ k, ((X ∩ B k).card : ℝ) ≤ X.card := by
  rw [card_cut C X]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- `|F(y) ∩ B k|` from the share. -/
lemma share_mul (C : Classes B inC W F) (t : ℕ) (y : V) (k : κ) :
    Symmetry.share (Fr St) B t y k * (B k).card = (Fr St t y ∩ B k).card := by
  have : ((B k).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (C.ne k)).ne'
  unfold Symmetry.share
  exact div_mul_cancel₀ _ this

section run
variable (h : Run p N St u v)
include h

variable {η ε₁ B₀ c₀ a κ₁ κ₂ ν β stop Sq : ℝ}

/-- **(L2) with weights for the classes.** The four rows of (L2) and (L6) are cases of it. -/
theorem weighted (C : Classes B inC W F) (q0 : 0 < p.q)
    (rows : ∀ k, ¬ Breaks p.q η (κ₂ * (p.q : ℝ) ^ 2) N St u v (B k) w) (κ0 : 0 ≤ κ₂) (o : κ → ℝ) (o0 : ∀ k, 0 ≤ o k)
    (o1 : ∀ k, o k ≤ 1) :
    (1 - η) * ∑ i : kept u v N B w, 1 / (p.q : ℝ) * (o (classOf i) * (cl p.q St u v i / p.q)) +
      ∑ i : kept u v N B w, 1 / (p.q : ℝ) * ∑ k, o k * (((news St u v w i ∩ B k).card : ℝ) / p.q) ≤
        ∑ k, o k * ((B k).card / (p.q : ℝ) ^ 2) + Fintype.card κ * κ₂ := by
  have _ := h
  have q0' : (0 : ℝ) < p.q := by exact_mod_cast q0
  have e1 : ∑ i : kept u v N B w, 1 / (p.q : ℝ) * (o (classOf i) * (cl p.q St u v i / p.q)) =
      ∑ k, o k * ((∑ t ∈ (joins u v N w).filter (fun t => leaf u v w t ∈ B k), (cl p.q St u v t : ℝ)) /
        (p.q : ℝ) ^ 2) := by
    have e : ∀ i : kept u v N B w, 1 / (p.q : ℝ) * (o (classOf i) * (cl p.q St u v i / p.q)) =
        ∑ k, if classOf i = k then o k * (cl p.q St u v i / (p.q : ℝ) ^ 2) else 0 := fun i => by
      rw [sum_ite_eq univ (classOf i), ite_eq_left (mem_univ _)]; field_simp
    simp_rw [e]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_class C (fun t => o k * (cl p.q St u v t / (p.q : ℝ) ^ 2)) k, ← mul_sum, sum_div]
  have e2 : ∑ i : kept u v N B w, 1 / (p.q : ℝ) * ∑ k, o k * (((news St u v w i ∩ B k).card : ℝ) / p.q) ≤
      ∑ k, o k * ((∑ t ∈ joins u v N w, ((news St u v w t ∩ B k).card : ℝ)) / (p.q : ℝ) ^ 2) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun k _ => ?_
    rw [sum_coe_sort (kept u v N B w) fun t => 1 / (p.q : ℝ) * (o k * (((news St u v w t ∩ B k).card : ℝ) / p.q)),
      sum_div, mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => ?_).trans
      (sum_le_sum fun t _ => le_of_eq ?_)
    · have := o0 k; positivity
    · field_simp
  rw [e1]
  refine (add_le_add_right e2 _).trans ?_
  rw [mul_sum, ← sum_add_distrib]
  have e3 : ∑ k, o k * ((B k).card / (p.q : ℝ) ^ 2) + Fintype.card κ * κ₂ =
      ∑ k, (o k * ((B k).card / (p.q : ℝ) ^ 2) + κ₂) := by simp [sum_add_distrib]
  rw [e3]
  refine sum_le_sum fun k _ => ?_
  have r := rows k
  unfold Breaks at r
  push Not at r
  set c := ∑ t ∈ (joins u v N w).filter (fun t => leaf u v w t ∈ B k), (cl p.q St u v t : ℝ)
  set d := ∑ t ∈ joins u v N w, ((news St u v w t ∩ B k).card : ℝ)
  have r1 : ((1 - η) * c + d) / (p.q : ℝ) ^ 2 ≤ (B k).card / (p.q : ℝ) ^ 2 + κ₂ := by
    rw [div_add' _ _ _ (by positivity)]
    exact div_le_div_of_nonneg_right r (by positivity)
  have r2 := mul_le_mul_of_nonneg_left r1 (o0 k)
  have r3 := mul_le_of_le_one_left κ0 (o1 k)
  calc (1 - η) * (o k * (c / (p.q : ℝ) ^ 2)) + o k * (d / (p.q : ℝ) ^ 2)
      = o k * (((1 - η) * c + d) / (p.q : ℝ) ^ 2) := by ring
    _ ≤ _ := by linarith

end run

end StarGame
