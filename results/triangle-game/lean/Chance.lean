import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Chebyshev

/-!
# Lemma 2: few pairs are ever better than chance

One vertex `w` is fixed. `N z ⊆ V` are the neighbours of `z` in a sparse graph, `Y ⊆ V` the vertices free to
`w`. `A l` are the classes of the `z`, `B k` those of `V`. No game.
-/

namespace Chance

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {U V I J : Type*} [DecidableEq V] [DecidableEq U] [DecidableEq I] [DecidableEq J]

/-- Edges from `S` to `Y`. -/
def edges (N : U → Finset V) (S : Finset U) (Y : Finset V) : ℕ := ∑ z ∈ S, (N z ∩ Y).card

/-- How much `z` has in `Y` above chance, one class `C`. -/
noncomputable def exc1 (N : U → Finset V) (Y C : Finset V) (z : U) : ℝ :=
  max 0 (((N z ∩ (C ∩ Y)).card : ℝ) - (N z ∩ C).card * ((C ∩ Y).card / C.card))

/-- How much `z` has in the class `C` above the mean density `h`. -/
noncomputable def dev1 (N : U → Finset V) (C : Finset V) (h : ℝ) (z : U) : ℝ :=
  max 0 (((N z ∩ C).card : ℝ) - h * C.card)

/-- The excess over chance, summed over the classes. -/
noncomputable def exc (N : U → Finset V) (B : J → Finset V) (Js : Finset J) (Y : Finset V) (z : U) : ℝ :=
  ∑ k ∈ Js, exc1 N Y (B k) z

/-- `(S, C)` is `δ`-regular with density `h` and error `ρ`. -/
def Regular (N : U → Finset V) (δ ρ h : ℝ) (S : Finset U) (C : Finset V) : Prop :=
  ∀ S' ⊆ S, ∀ C' ⊆ C, δ * S.card ≤ S'.card → δ * C.card ≤ C'.card →
    |(edges N S' C' : ℝ) - h * S'.card * C'.card| ≤ ρ * S'.card * C'.card

/-- No dense spots: at most `d (|S||C| + x)` edges between any two sets. -/
def Sparse (N : U → Finset V) (d x : ℝ) : Prop :=
  ∀ (S : Finset U) (C : Finset V), (edges N S C : ℝ) ≤ d * (S.card * C.card + x)

variable {N : U → Finset V} {δ ρ h d x : ℝ}

/-- The sum of positive parts is the sum over the set where the term is positive. -/
lemma sum_pos_part (S : Finset U) (f : U → ℝ) : ∃ S' ⊆ S, ∑ z ∈ S, max 0 (f z) = ∑ z ∈ S', f z := by
  classical
  refine ⟨S.filter fun z => 0 < f z, filter_subset _ _, ?_⟩
  rw [sum_filter]
  refine sum_congr rfl fun z _ => ?_
  split_ifs with hz
  · exact max_eq_right hz.le
  · exact max_eq_left (not_lt.1 hz)

lemma edges_cast (S : Finset U) (Y : Finset V) : (edges N S Y : ℝ) = ∑ z ∈ S, ((N z ∩ Y).card : ℝ) := by
  simp [edges]

lemma edges_mono (S : Finset U) {Y Y' : Finset V} (h : Y ⊆ Y') : edges N S Y ≤ edges N S Y' :=
  sum_le_sum fun _ _ => card_le_card (inter_subset_inter_left h)

/-- Any pair of classes: the excess is at most the number of edges. -/
lemma exc1_sum_sparse (sp : Sparse N d x) (S : Finset U) (Y C : Finset V) :
    ∑ z ∈ S, exc1 N Y C z ≤ d * (S.card * C.card + x) := by
  refine le_trans ?_ (sp S C)
  rw [edges_cast]
  refine sum_le_sum fun z _ => max_le (Nat.cast_nonneg _) ?_
  have : ((N z ∩ (C ∩ Y)).card : ℝ) ≤ (N z ∩ C).card := by
    exact_mod_cast card_le_card (inter_subset_inter_left inter_subset_left)
  have : (0 : ℝ) ≤ (N z ∩ C).card * ((C ∩ Y).card / C.card) := by positivity
  linarith

/-- **One regular pair.** The excess over chance is small on average, for every set `Y`. -/
lemma exc1_sum_regular (sp : Sparse N d x) {S : Finset U} {C : Finset V} (reg : Regular N δ ρ h S C)
    (d0 : 0 ≤ d) (x0 : 0 ≤ x) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (ρ0 : 0 ≤ ρ) (Y : Finset V) :
    ∑ z ∈ S, exc1 N Y C z ≤ (2 * ρ + d * δ) * (S.card * C.card) + d * x := by
  obtain ⟨S', sub, eq⟩ := sum_pos_part S fun z =>
    ((N z ∩ (C ∩ Y)).card : ℝ) - (N z ∩ C).card * ((C ∩ Y).card / C.card)
  have eq' : ∑ z ∈ S, exc1 N Y C z = edges N S' (C ∩ Y) - edges N S' C * ((C ∩ Y).card / C.card) := by
    unfold exc1
    rw [eq, sum_sub_distrib, ← sum_mul, ← edges_cast, ← edges_cast]
  have s1 : (S'.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card sub
  have c1 : ((C ∩ Y).card : ℝ) ≤ C.card := by exact_mod_cast card_le_card inter_subset_left
  have s0 : (0 : ℝ) ≤ S'.card := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ (C ∩ Y).card := Nat.cast_nonneg _
  have e0 : (0 : ℝ) ≤ edges N S' C * ((C ∩ Y).card / C.card) := by positivity
  have small : (S'.card : ℝ) * (C ∩ Y).card ≤ δ * (S.card * C.card) →
      ∑ z ∈ S, exc1 N Y C z ≤ (2 * ρ + d * δ) * (S.card * C.card) + d * x := fun hs => by
    have a := sp S' (C ∩ Y)
    have b := mul_le_mul_of_nonneg_left hs d0
    have : 0 ≤ 2 * ρ * ((S.card : ℝ) * C.card) := by positivity
    rw [eq']; nlinarith
  by_cases hS : δ * S.card ≤ S'.card
  · by_cases hC : δ * C.card ≤ (C ∩ Y).card
    · rcases C.eq_empty_or_nonempty with rfl | ne
      · refine small ?_; simp
      have cp : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
      have r1 := (abs_le.1 (reg S' sub (C ∩ Y) inter_subset_left hS hC)).2
      have r2 := (abs_le.1 (reg S' sub C subset_rfl hS (by nlinarith))).1
      have r3 := mul_le_mul_of_nonneg_right r2 (div_nonneg c0 cp.le : (0 : ℝ) ≤ (C ∩ Y).card / C.card)
      have k1 : -(ρ * S'.card * C.card) * ((C ∩ Y).card / C.card) = -(ρ * S'.card * (C ∩ Y).card) := by
        field_simp
      have k2 : ((edges N S' C : ℝ) - h * S'.card * C.card) * ((C ∩ Y).card / C.card) =
          edges N S' C * ((C ∩ Y).card / C.card) - h * S'.card * (C ∩ Y).card := by field_simp
      rw [k1, k2] at r3
      have m : (S'.card : ℝ) * (C ∩ Y).card ≤ S.card * C.card := mul_le_mul s1 c1 c0 (Nat.cast_nonneg _)
      have m' := mul_le_mul_of_nonneg_left m ρ0
      have : 0 ≤ d * δ * ((S.card : ℝ) * C.card) := by positivity
      have : 0 ≤ d * x := mul_nonneg d0 x0
      rw [eq']; linarith
    · refine small ?_
      have := mul_le_mul s1 (not_le.1 hC).le c0 (Nat.cast_nonneg _)
      linarith
  · refine small ?_
    have := mul_le_mul (not_le.1 hS).le c1 c0 (by positivity)
    linarith

/-- The same for the excess over the mean density. -/
lemma dev1_sum_regular (sp : Sparse N d x) {S : Finset U} {C : Finset V} (reg : Regular N δ ρ h S C)
    (d0 : 0 ≤ d) (x0 : 0 ≤ x) (h0 : 0 ≤ h) (δ1 : δ ≤ 1) (δ0 : 0 ≤ δ) (ρ0 : 0 ≤ ρ) :
    ∑ z ∈ S, dev1 N C h z ≤ (ρ + d * δ) * (S.card * C.card) + d * x := by
  obtain ⟨S', sub, eq⟩ := sum_pos_part S fun z => ((N z ∩ C).card : ℝ) - h * C.card
  have eq' : ∑ z ∈ S, dev1 N C h z = edges N S' C - h * S'.card * C.card := by
    unfold dev1
    rw [eq, sum_sub_distrib, ← edges_cast, sum_const, nsmul_eq_mul]; ring
  have s1 : (S'.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card sub
  have c0 : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
  have hh : 0 ≤ h * S'.card * C.card := by positivity
  have dx : 0 ≤ d * x := mul_nonneg d0 x0
  have dδ : 0 ≤ d * δ * ((S.card : ℝ) * C.card) := by positivity
  rw [eq']
  by_cases hS : δ * S.card ≤ S'.card
  · have r := (abs_le.1 (reg S' sub C subset_rfl hS (by nlinarith))).2
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s1 c0) ρ0
    linarith
  · have a := sp S' C
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (not_le.1 hS).le c0) d0
    have : 0 ≤ ρ * ((S.card : ℝ) * C.card) := by positivity
    linarith

/-- **Time.** If `Y'` has lost few vertices of `Y`, the excess has grown little, up to the deviation from the
class means. -/
lemma exc1_later (h0 : 0 ≤ h) {Y Y' : Finset V} (sub : Y' ⊆ Y) (C : Finset V) (z : U) :
    exc1 N Y' C z ≤ exc1 N Y C z + (dev1 N C h z + h * ((C ∩ Y) \ (C ∩ Y')).card) := by
  have E0 : 0 ≤ exc1 N Y C z := le_max_left _ _
  have D0 : 0 ≤ dev1 N C h z := le_max_left _ _
  refine max_le (by positivity) ?_
  rcases C.eq_empty_or_nonempty with rfl | ne
  · simp; positivity
  have cp : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
  have a : ((N z ∩ (C ∩ Y')).card : ℝ) ≤ (N z ∩ (C ∩ Y)).card := by
    exact_mod_cast card_le_card (inter_subset_inter_left (inter_subset_inter_left sub))
  have b : ((C ∩ Y).card : ℝ) = (C ∩ Y').card + ((C ∩ Y) \ (C ∩ Y')).card := by
    have := card_sdiff_add_card_eq_card (inter_subset_inter_left sub : C ∩ Y' ⊆ C ∩ Y)
    push_cast [← this]; ring
  have e1 : ((N z ∩ (C ∩ Y)).card : ℝ) - (N z ∩ C).card * ((C ∩ Y).card / C.card) ≤ exc1 N Y C z :=
    le_max_right _ _
  have e2 : ((N z ∩ C).card : ℝ) - h * C.card ≤ dev1 N C h z := le_max_right _ _
  set t := (((C ∩ Y) \ (C ∩ Y')).card : ℝ) with ht
  have t1 : t / C.card ≤ 1 := by
    rw [div_le_one cp]
    rw [ht]
    exact_mod_cast card_le_card ((sdiff_subset (s := C ∩ Y) (t := C ∩ Y')).trans inter_subset_left)
  have t0 : 0 ≤ t / C.card := by positivity
  have e3 : ((N z ∩ C).card : ℝ) * (t / C.card) ≤ dev1 N C h z + h * t := by
    have a1 := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.1 e2) t0
    have a2 : (dev1 N C h z + h * C.card) * (t / C.card) = dev1 N C h z * (t / C.card) + h * t := by
      field_simp
    have a3 := mul_le_of_le_one_right D0 t1
    linarith
  have e4 : ((N z ∩ C).card : ℝ) * ((C ∩ Y).card / C.card) =
      (N z ∩ C).card * ((C ∩ Y').card / C.card) + (N z ∩ C).card * (t / C.card) := by
    rw [b]; ring
  linarith

/-- **Levels.** If `z` has some more edges, `N' z ⊇ N z`, the excess over a class grows at most by their number. -/
lemma exc1_more {N' : U → Finset V} {z : U} (sub : N z ⊆ N' z) (Y C : Finset V) :
    exc1 N' Y C z ≤ exc1 N Y C z + ((N' z \ N z) ∩ C).card := by
  have E0 : 0 ≤ exc1 N Y C z := le_max_left _ _
  refine max_le (by positivity) ?_
  have e1 : ((N z ∩ (C ∩ Y)).card : ℝ) - (N z ∩ C).card * ((C ∩ Y).card / C.card) ≤ exc1 N Y C z :=
    le_max_right _ _
  have a : ((N' z ∩ (C ∩ Y)).card : ℝ) ≤ (N z ∩ (C ∩ Y)).card + ((N' z \ N z) ∩ C).card := by
    have : N' z ∩ (C ∩ Y) ⊆ (N z ∩ (C ∩ Y)) ∪ ((N' z \ N z) ∩ C) := fun v hv => by
      simp only [mem_inter, mem_union, mem_sdiff] at hv ⊢; tauto
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have b : ((N z ∩ C).card : ℝ) * ((C ∩ Y).card / C.card) ≤ (N' z ∩ C).card * ((C ∩ Y).card / C.card) := by
    gcongr
  linarith

/-! ### All classes, all degrees, all times -/

/-- A partition of the `z` and of `V` for one graph `N`. `h l k` is the density of the pair of classes `(l, k)`;
pairs that aren't regular have `h = 0`, and their area is at most `a`. -/
structure Classes (N : U → Finset V) (δ ρ H a : ℝ) (A : I → Finset U) (Is : Finset I) (B : J → Finset V)
    (Js : Finset J) (h : I → J → ℝ) : Prop where
  h0 : ∀ l k, 0 ≤ h l k
  hH : ∀ l k, h l k ≤ H
  regular : ∃ Bad ⊆ Is ×ˢ Js, (∀ p ∈ Is ×ˢ Js, p ∉ Bad → Regular N δ ρ (h p.1 p.2) (A p.1) (B p.2)) ∧
    (∀ p ∈ Bad, h p.1 p.2 = 0) ∧ ∑ p ∈ Bad, ((A p.1).card : ℝ) * (B p.2).card ≤ a

variable {H a : ℝ} {A : I → Finset U} {Is : Finset I} {B : J → Finset V} {Js : Finset J} {hh : I → J → ℝ}

/-- The sum over all classes of excess plus deviation. `M` bounds the area of all pairs of classes. -/
lemma total (cl : Classes N δ ρ H a A Is B Js hh) (sp : Sparse N d x) (d0 : 0 ≤ d) (x0 : 0 ≤ x) (δ0 : 0 ≤ δ)
    (δ1 : δ ≤ 1) (ρ0 : 0 ≤ ρ) {M : ℝ} (hM : ∑ p ∈ Is ×ˢ Js, ((A p.1).card : ℝ) * (B p.2).card ≤ M)
    (Y : Finset V) :
    ∑ p ∈ Is ×ˢ Js, ∑ z ∈ A p.1, (exc1 N Y (B p.2) z + dev1 N (B p.2) (hh p.1 p.2) z) ≤
      (3 * ρ + 2 * (d * δ)) * M + 2 * d * a + 2 * (Is.card * Js.card) * (d * x) := by
  obtain ⟨Bad, sub, good, bad, area⟩ := cl.regular
  have dδ : 0 ≤ d * δ := mul_nonneg d0 δ0
  have one : ∀ p ∈ Is ×ˢ Js, ∑ z ∈ A p.1, (exc1 N Y (B p.2) z + dev1 N (B p.2) (hh p.1 p.2) z) ≤
      (3 * ρ + 2 * (d * δ)) * (((A p.1).card : ℝ) * (B p.2).card) + 2 * (d * x) +
        if p ∈ Bad then 2 * d * (((A p.1).card : ℝ) * (B p.2).card) else 0 := by
    intro p hp
    have ar : 0 ≤ ((A p.1).card : ℝ) * (B p.2).card := by positivity
    rw [sum_add_distrib]
    split_ifs with hb
    · have e1 := exc1_sum_sparse sp (A p.1) Y (B p.2)
      have e2 : ∑ z ∈ A p.1, dev1 N (B p.2) (hh p.1 p.2) z ≤ d * ((A p.1).card * (B p.2).card + x) := by
        refine le_trans (sum_le_sum fun z _ => ?_) ((edges_cast _ _).symm.le.trans (sp (A p.1) (B p.2)))
        rw [bad p hb]; unfold dev1; simp
      have : 0 ≤ (3 * ρ + 2 * (d * δ)) * (((A p.1).card : ℝ) * (B p.2).card) := by positivity
      linarith
    · have r := good p hp hb
      have e1 := exc1_sum_regular sp r d0 x0 δ0 δ1 ρ0 Y
      have e2 := dev1_sum_regular sp r d0 x0 (cl.h0 _ _) δ1 δ0 ρ0
      linarith
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_product, nsmul_eq_mul, ← sum_filter,
    filter_mem_eq_inter, inter_eq_right.2 sub, ← mul_sum]
  have m1 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 3 * ρ + 2 * (d * δ))
  have m2 := mul_le_mul_of_nonneg_left area (by positivity : 0 ≤ 2 * d)
  push_cast
  linarith

/-- **Lemma 2 for one `w`.** `Λ` is a finite set of graphs (levels) and `Ys` a finite set of sets (times). `O` are
the `z`, all in classes, that at some moment have more than `μ + s + H r` above chance, where the moment differs
from a level by at most `s` edges at `z` and from a time by at most `r` vertices. Then `|O| μ` is at most
`|Λ| |Ys|` times the bound of `total`. -/
theorem few_off {Λ : Type*} (Ls : Finset Λ) (Nl : Λ → U → Finset V) (hl : Λ → I → J → ℝ)
    (cl : ∀ i ∈ Ls, Classes (Nl i) δ ρ H a A Is B Js (hl i)) (sp : ∀ i ∈ Ls, Sparse (Nl i) d x)
    (d0 : 0 ≤ d) (x0 : 0 ≤ x) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (ρ0 : 0 ≤ ρ) {M : ℝ}
    (hM : ∑ p ∈ Is ×ˢ Js, ((A p.1).card : ℝ) * (B p.2).card ≤ M)
    (disj : ∀ k ∈ Js, ∀ k' ∈ Js, k ≠ k' → Disjoint (B k) (B k')) (Ys : Finset (Finset V)) {μ s r : ℝ}
    (H0 : 0 ≤ H) (O : Finset U)
    (off : ∀ z ∈ O, ∃ l ∈ Is, z ∈ A l ∧ ∃ i ∈ Ls, ∃ Y ∈ Ys, ∃ (N' : U → Finset V) (Y' : Finset V),
      Nl i z ⊆ N' z ∧ ((N' z \ Nl i z).card : ℝ) ≤ s ∧ Y' ⊆ Y ∧ ((Y \ Y').card : ℝ) ≤ r ∧
      μ + s + H * r < exc N' B Js Y' z) :
    O.card * μ ≤ Ls.card * Ys.card *
      ((3 * ρ + 2 * (d * δ)) * M + 2 * d * a + 2 * (Is.card * Js.card) * (d * x)) := by
  classical
  -- the cost of `z` in class `l` for level `i` and time `Y`
  set f : Λ → Finset V → I → U → ℝ := fun i Y l z =>
    ∑ k ∈ Js, (exc1 (Nl i) Y (B k) z + dev1 (Nl i) (B k) (hl i l k) z) with hf
  have f0 : ∀ i Y l z, 0 ≤ f i Y l z := fun i Y l z =>
    sum_nonneg fun k _ => add_nonneg (le_max_left _ _) (le_max_left _ _)
  have parts : ∀ X : Finset V, ∑ k ∈ Js, ((X ∩ B k).card : ℝ) ≤ X.card := fun X => by
    have : (Js.biUnion fun k => X ∩ B k).card = ∑ k ∈ Js, (X ∩ B k).card :=
      card_biUnion fun k hk k' hk' ne =>
        (disj k hk k' hk' ne).mono inter_subset_right inter_subset_right
    exact_mod_cast this ▸ card_le_card (biUnion_subset.2 fun k _ => inter_subset_left)
  have big : ∀ z ∈ O, μ ≤ ∑ i ∈ Ls, ∑ Y ∈ Ys, ∑ l ∈ Is, if z ∈ A l then f i Y l z else 0 := by
    intro z hz
    obtain ⟨l, hl', zl, i, hi, Y, hY, N', Y', sN, cs, sY, cr, lt⟩ := off z hz
    have step : exc N' B Js Y' z ≤ f i Y l z + s + H * r := by
      have a1 : ∀ k ∈ Js, exc1 N' Y' (B k) z ≤ (exc1 (Nl i) Y (B k) z + dev1 (Nl i) (B k) (hl i l k) z) +
          H * ((Y \ Y') ∩ B k).card + ((N' z \ Nl i z) ∩ B k).card := fun k _ => by
        have b1 := exc1_more (N := Nl i) sN Y' (B k)
        have b2 := exc1_later (N := Nl i) ((cl i hi).h0 l k) sY (B k) z
        have e : (B k ∩ Y) \ (B k ∩ Y') = (Y \ Y') ∩ B k := by
          ext v; simp only [mem_inter, mem_sdiff]; tauto
        rw [e] at b2
        have b3 := mul_le_mul_of_nonneg_right ((cl i hi).hH l k)
          (Nat.cast_nonneg ((Y \ Y') ∩ B k).card : (0 : ℝ) ≤ _)
        linarith
      have a2 := sum_le_sum a1
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at a2
      have a3 := parts (N' z \ Nl i z)
      have a4 := mul_le_mul_of_nonneg_left ((parts (Y \ Y')).trans cr) H0
      unfold exc
      linarith
    have m1 : f i Y l z ≤ ∑ l ∈ Is, if z ∈ A l then f i Y l z else 0 := by
      have := single_le_sum (f := fun l => if z ∈ A l then f i Y l z else 0)
        (fun l _ => by split_ifs; exacts [f0 _ _ _ _, le_rfl]) hl'
      simpa [zl] using this
    have n0 : ∀ i Y, 0 ≤ ∑ l ∈ Is, if z ∈ A l then f i Y l z else 0 := fun i Y =>
      sum_nonneg fun l _ => by split_ifs; exacts [f0 _ _ _ _, le_rfl]
    have m2 := single_le_sum (f := fun Y => ∑ l ∈ Is, if z ∈ A l then f i Y l z else 0) (fun Y _ => n0 i Y) hY
    have m3 := single_le_sum (f := fun i => ∑ Y ∈ Ys, ∑ l ∈ Is, if z ∈ A l then f i Y l z else 0)
      (fun i _ => sum_nonneg fun Y _ => n0 i Y) hi
    linarith
  calc (O.card : ℝ) * μ = ∑ z ∈ O, μ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ O, ∑ i ∈ Ls, ∑ Y ∈ Ys, ∑ l ∈ Is, if z ∈ A l then f i Y l z else 0 := sum_le_sum big
    _ = ∑ i ∈ Ls, ∑ Y ∈ Ys, ∑ l ∈ Is, ∑ z ∈ O, if z ∈ A l then f i Y l z else 0 := by
        rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun Y _ => ?_
        rw [sum_comm]
    _ ≤ ∑ i ∈ Ls, ∑ Y ∈ Ys, ((3 * ρ + 2 * (d * δ)) * M + 2 * d * a + 2 * (Is.card * Js.card) * (d * x)) := by
        refine sum_le_sum fun i hi => sum_le_sum fun Y _ => ?_
        refine le_trans (sum_le_sum fun l _ => ?_)
          (((sum_product Is Js _).symm.trans_le (total (cl i hi) (sp i hi) d0 x0 δ0 δ1 ρ0 hM Y)))
        rw [← sum_filter]
        calc _ ≤ ∑ z ∈ A l, f i Y l z :=
              sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2) fun z _ _ => f0 _ _ _ _
          _ = _ := by rw [hf]; exact sum_comm
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- **Finitely many times are enough.** If the sets `Y t` only shrink, at most `|Y 0| / (r + 1) + 1` of them come
before each other one with at most `r` more vertices. -/
lemma few_times (Y : ℕ → Finset V) (anti : ∀ s t, s ≤ t → Y t ⊆ Y s) (r : ℕ) :
    ∃ Ys : Finset (Finset V), Ys.card ≤ (Y 0).card / (r + 1) + 1 ∧
      ∀ t, ∃ X ∈ Ys, Y t ⊆ X ∧ (X \ Y t).card ≤ r := by
  classical
  -- for each value of `|Y t| / (r + 1)` the first such time
  let v : ℕ → ℕ := fun t => (Y t).card / (r + 1)
  let first : ℕ → Finset V := fun j => if hj : ∃ t, v t = j then Y (Nat.find hj) else ∅
  refine ⟨(range ((Y 0).card / (r + 1) + 1)).image first, card_image_le.trans (card_range _).le, fun t => ?_⟩
  have ex : ∃ t', v t' = v t := ⟨t, rfl⟩
  have le : Nat.find ex ≤ t := Nat.find_min' ex rfl
  have sub := anti _ _ le
  refine ⟨first (v t), mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le
    (Nat.div_le_div_right (card_le_card (anti 0 t (Nat.zero_le _)))))), ?_⟩
  have e : first (v t) = Y (Nat.find ex) := dite_eq_left ex
  rw [e]
  refine ⟨sub, ?_⟩
  have same : (Y (Nat.find ex)).card / (r + 1) = (Y t).card / (r + 1) := Nat.find_spec ex
  rw [card_sdiff_of_subset sub]
  have a1 := Nat.div_add_mod (Y (Nat.find ex)).card (r + 1)
  have a2 := Nat.div_add_mod (Y t).card (r + 1)
  have a3 := Nat.mod_lt (Y (Nat.find ex)).card (Nat.succ_pos r)
  rw [same] at a1
  have a4 : (Y (Nat.find ex)).card ≤ (Y t).card + r := by
    have : (r + 1) * ((Y t).card / (r + 1)) ≤ (Y t).card := Nat.mul_div_le _ _
    have a5 : (Y (Nat.find ex)).card % (r + 1) ≤ r := Nat.lt_succ_iff.1 a3
    linarith
  exact Nat.sub_le_iff_le_add'.2 a4

end Chance
