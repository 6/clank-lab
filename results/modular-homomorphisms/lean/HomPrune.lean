import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi

namespace HomPrune

section Cancellation

variable {A : Type*} [Finite A]

/-- A self-map with prime-th iterate equal to the identity has the same
number of points modulo the prime as its fixed locus. -/
theorem card_modEq_fixed {p : ℕ} (hp : p.Prime) (f : Function.End A) (hf : f ^ p = 1)
    (P : A → Prop) (hP : ∀ a, f a = a ↔ P a) :
    Nat.card A ≡ Nat.card {a // P a} [MOD p] := by
  classical
  letI := Fintype.ofFinite A
  letI : Fact p.Prime := ⟨hp⟩
  have h := @Equiv.Perm.card_fixedPoints_modEq A _ _ f p 1 _ (by simpa using hf)
  have he : Nat.card f.fixedPoints = Nat.card {a // P a} :=
    Nat.card_congr (Equiv.subtypeEquivRight hP)
  rw [← he, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h

end Cancellation

variable {X V : Type*}

/-- A homomorphism of simple graphs equipped with an arbitrary partial pin
map on the source vertices. -/
@[ext]
structure PinnedColoring (S : SimpleGraph X) (G : SimpleGraph V) (pins : X → Option V) where
  toFun : X → V
  map_adj : ∀ {x y}, S.Adj x y → G.Adj (toFun x) (toFun y)
  pin_eq : ∀ x v, pins x = some v → toFun x = v

instance [Finite X] [Finite V] {S : SimpleGraph X} {G : SimpleGraph V} {pins : X → Option V} :
    Finite (PinnedColoring S G pins) :=
  Finite.of_injective PinnedColoring.toFun (fun _ _ => PinnedColoring.ext)

variable {S : SimpleGraph X} {G : SimpleGraph V} {pins : X → Option V}

/-- The selected leaves share a single neighbor outside the selected set. -/
structure SiblingLeaves (G : SimpleGraph V) (D : Set V) (parent : V) : Prop where
  parent_outside : parent ∉ D
  adj_iff_parent : ∀ d ∈ D, ∀ y, G.Adj d y ↔ y = parent

/-- Translate the labels on the selected set, and fix every other vertex. -/
noncomputable def rotate {p : ℕ} {D : Set V} (label : D ≃ ZMod p) (k : ZMod p) (x : V) : V := by
  classical
  exact if h : x ∈ D then (label.symm (k + label ⟨x, h⟩) : V) else x

@[simp] theorem rotate_zero {p : ℕ} {D : Set V} (label : D ≃ ZMod p) (x : V) :
    rotate label 0 x = x := by
  classical
  by_cases hx : x ∈ D <;> simp [rotate, hx]

theorem rotate_mem {p : ℕ} {D : Set V} (label : D ≃ ZMod p)
    (k : ZMod p) {x : V} (hx : x ∈ D) : rotate label k x ∈ D := by
  simp only [rotate, dif_pos hx]
  exact (label.symm _).property

theorem rotate_add {p : ℕ} {D : Set V} (label : D ≃ ZMod p) (k l : ZMod p) (x : V) :
    rotate label (k + l) x = rotate label k (rotate label l x) := by
  classical
  by_cases hx : x ∈ D
  · have hm := rotate_mem label l hx
    have hc : (⟨rotate label l x, hm⟩ : D) = label.symm (l + label ⟨x, hx⟩) := by
      apply Subtype.ext
      simp [rotate, hx]
    rw [show rotate label (k+l) x = (label.symm (k+l+label ⟨x,hx⟩) : V) from by
      simp [rotate, hx]]
    rw [show rotate label k (rotate label l x) =
      (label.symm (k + label ⟨rotate label l x, hm⟩) : V) from by
        change (if h : rotate label l x ∈ D then
          (label.symm (k + label ⟨rotate label l x, h⟩) : V) else rotate label l x) = _
        exact dif_pos hm]
    rw [hc, label.apply_symm_apply, add_assoc]
  · simp [rotate, hx]

theorem rotate_one_fixed_iff {p : ℕ} (hp : p.Prime) {D : Set V} (label : D ≃ ZMod p) (x : V) :
    rotate label 1 x = x ↔ x ∉ D := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hx : x ∈ D
  · simp only [hx, not_true_eq_false, iff_false, rotate, dif_pos]
    intro he
    have heq : label.symm (1 + label ⟨x, hx⟩) = (⟨x, hx⟩ : D) := Subtype.ext he
    have h := congrArg label heq
    rw [label.apply_symm_apply] at h
    exact one_ne_zero (add_right_cancel (h.trans (zero_add _).symm))
  · simp [rotate, hx]

theorem rotate_map_adj {p : ℕ} {D : Set V} {parent : V} (hD : SiblingLeaves G D parent)
    (label : D ≃ ZMod p) (k : ZMod p) {x y : V} (hxy : G.Adj x y) :
    G.Adj (rotate label k x) (rotate label k y) := by
  classical
  by_cases hx : x ∈ D
  · have hy := (hD.adj_iff_parent x hx y).mp hxy
    subst y
    rw [show rotate label k parent = parent by simp [rotate, hD.parent_outside]]
    exact (hD.adj_iff_parent _ (rotate_mem label k hx) _).mpr rfl
  · by_cases hy : y ∈ D
    · have hpar := (hD.adj_iff_parent y hy x).mp hxy.symm
      subst x
      rw [show rotate label k parent = parent by simp [rotate, hD.parent_outside]]
      exact ((hD.adj_iff_parent _ (rotate_mem label k hy) _).mpr rfl).symm
    · simpa [rotate, hx, hy] using hxy

variable {D : Set V} {parent : V}

/-- The target rotation acts on pinned solutions when all pins lie outside
the selected leaves. -/
noncomputable def rotateColoring {p : ℕ} (hD : SiblingLeaves G D parent) (label : D ≃ ZMod p)
    (k : ZMod p) (hPins : ∀ x v, pins x = some v → v ∉ D) :
    Function.End (PinnedColoring S G pins) := fun f =>
  ⟨fun x => rotate label k (f.toFun x), fun he => rotate_map_adj hD label k (f.map_adj he),
    fun x v hv => by simp [f.pin_eq x v hv, rotate, hPins x v hv]⟩

theorem rotateColoring_pow {p : ℕ} (hD : SiblingLeaves G D parent) (label : D ≃ ZMod p)
    (hPins : ∀ x v, pins x = some v → v ∉ D) (n : ℕ) :
    rotateColoring (S := S) hD label 1 hPins ^ n =
      rotateColoring (S := S) hD label (n : ZMod p) hPins := by
  induction n with
  | zero =>
    funext f
    apply PinnedColoring.ext
    funext x
    change f.toFun x = rotate label (0 : ℕ) (f.toFun x)
    simp
  | succ n ih =>
    rw [pow_succ', ih, Nat.cast_succ, add_comm (n : ZMod p) 1]
    funext f
    apply PinnedColoring.ext
    funext x
    exact (rotate_add label 1 n (f.toFun x)).symm

theorem rotateColoring_fixed_iff {p : ℕ} (hp : p.Prime) (hD : SiblingLeaves G D parent)
    (label : D ≃ ZMod p) (hPins : ∀ x v, pins x = some v → v ∉ D)
    (f : PinnedColoring S G pins) :
    rotateColoring hD label 1 hPins f = f ↔ ∀ x, f.toFun x ∉ D := by
  constructor
  · intro h x
    exact (rotate_one_fixed_iff hp label (f.toFun x)).mp
      (congrArg (fun g : PinnedColoring S G pins => g.toFun x) h)
  · intro h
    apply PinnedColoring.ext
    funext x
    exact (rotate_one_fixed_iff hp label (f.toFun x)).mpr (h x)

/-- A pin outside the selected set, expressed as a color in the induced
target on the complement. -/
def restrictPins (pins : X → Option V) (outside : ∀ x v, pins x = some v → v ∉ D)
    (x : X) : Option (Dᶜ : Set V) :=
  match h : pins x with
  | none => none
  | some v => some ⟨v, outside x v h⟩

theorem restrictPins_eq_some (outside : ∀ x v, pins x = some v → v ∉ D)
    (x : X) (v : (Dᶜ : Set V)) :
    restrictPins pins outside x = some v ↔ pins x = some v.val := by
  unfold restrictPins
  split
  · simp_all
  · rename_i w hw
    simp [hw, Subtype.ext_iff]

/-- Solutions avoiding the selected leaves are exactly the solutions in the
induced target graph with its restricted pins. -/
def avoidColoringsEquiv (outside : ∀ x v, pins x = some v → v ∉ D) :
    {f : PinnedColoring S G pins // ∀ x, f.toFun x ∉ D} ≃
      PinnedColoring S (G.induce Dᶜ) (restrictPins pins outside) where
  toFun f :=
    ⟨fun x => ⟨f.val.toFun x, f.property x⟩, fun h => f.val.map_adj h,
      fun x v h => Subtype.ext (f.val.pin_eq x v.val ((restrictPins_eq_some outside x v).mp h))⟩
  invFun f := ⟨
    ⟨fun x => (f.toFun x).val, fun h => f.map_adj h, fun x v h => by
      let rv : (Dᶜ : Set V) := ⟨v, outside x v h⟩
      exact congrArg Subtype.val (f.pin_eq x rv ((restrictPins_eq_some outside x rv).mpr h))⟩,
    fun x => (f.toFun x).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Removing a set of a prime number of sibling leaves preserves the count
modulo that prime, when the existing pins already avoid these leaves. -/
theorem card_modEq_delete_sibling_leaves [Finite X] [Finite V] {p : ℕ} (hp : p.Prime)
    (hD : SiblingLeaves G D parent) (hcard : Nat.card D = p)
    (outside : ∀ x v, pins x = some v → v ∉ D) :
    Nat.card (PinnedColoring S G pins) ≡
      Nat.card (PinnedColoring S (G.induce Dᶜ) (restrictPins pins outside)) [MOD p] := by
  classical
  letI := Fintype.ofFinite D
  letI : NeZero p := ⟨hp.ne_zero⟩
  let label : D ≃ ZMod p := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, hcard, ZMod.card])
  have hpow : rotateColoring (S := S) hD label 1 outside ^ p = 1 := by
    rw [rotateColoring_pow, ZMod.natCast_self]
    funext f
    apply PinnedColoring.ext
    funext x
    exact rotate_zero label (f.toFun x)
  rw [← Nat.card_congr (avoidColoringsEquiv (S := S) outside)]
  exact card_modEq_fixed hp _ hpow _ (rotateColoring_fixed_iff hp hD label outside)

end HomPrune
