import Main
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
namespace Cage
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]
variable {U V : Type} [DecidableEq V]

theorem sum_erase_one (w : V → K) (l : List V) (a : V) (ha : a ∈ l) :
    (l.map w).sum = w a + ((l.erase a).map w).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    by_cases h : b = a
    · subst b
      simp
    · rw [List.erase_cons_tail (by simpa using h)]
      simp only [List.map_cons, List.sum_cons]
      have := ih (by grind)
      grind

theorem inject_weight (l : List U) (d : List V) (w : U → K) (v : V → K)
    (f : U → V) (hn : l.Nodup)
    (hv : ∀ b ∈ d, 0 ≤ v b)
    (hf : ∀ a ∈ l, f a ∈ d)
    (hi : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b)
    (hw : ∀ a ∈ l, w a ≤ v (f a)) :
    (l.map w).sum ≤ (d.map v).sum := by
  induction l generalizing d with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact nonneg_map v d hv
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    rw [sum_erase_one v d (f a) (hf a (by simp)), List.map_cons, List.sum_cons]
    have hs := ih (d.erase (f a)) hn (fun b hb => hv b (List.mem_of_mem_erase hb))
      (fun b hb => (List.mem_erase_of_ne (by grind : f b ≠ f a)).mpr (hf b (by simp [hb])))
      (by grind) (by grind)
    have := hw a (by simp)
    grind

def pack (l : List V) (t : List U) : List (V × U) :=
  l.flatMap fun b => t.map fun c => (b,c)

omit [DecidableEq V] in
theorem pack_mem (l : List V) (t : List U) (y : V × U) :
    y ∈ pack l t ↔ y.1 ∈ l ∧ y.2 ∈ t := by
  rcases y with ⟨a,b⟩
  simp [pack]

omit [DecidableEq V] in
theorem concat (a b : List K) : (a ++ b).sum = a.sum + b.sum := by
  induction a <;> simp only [List.nil_append,List.sum_nil,List.cons_append,List.sum_cons] <;> grind

omit [DecidableEq V] in
theorem pack_weight (l : List V) (t : List U) (v : V → K) (u : U → K) :
    ((pack l t).map fun y => v y.1 * u y.2).sum = (l.map v).sum * (t.map u).sum := by
  induction l with
  | nil => simp [pack]; grind
  | cons b l ih =>
    have s : (t.map (fun c => v b * u c)).sum = v b * (t.map u).sum := by
      clear ih
      induction t <;> simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] <;> grind
    unfold pack at *
    rw [List.flatMap_cons,List.map_append,concat,ih,List.map_map]
    simp only [Function.comp_def,List.map_cons,List.sum_cons]
    grind

variable {W : Type} [DecidableEq W]
theorem code_weight (l : List U) (d : List V) (t : List W)
    (w : U → K) (v : V → K) (u : W → K) (f : U → V × W)
    (hn : l.Nodup)
    (hv : ∀ b ∈ d, 0 ≤ v b)
    (hu : ∀ c ∈ t, 0 ≤ u c)
    (hf : ∀ a ∈ l, (f a).1 ∈ d ∧ (f a).2 ∈ t)
    (hi : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b)
    (hw : ∀ a ∈ l, w a ≤ v (f a).1 * u (f a).2) :
    (l.map w).sum ≤ (d.map v).sum * (t.map u).sum := by
  rw [←pack_weight]
  refine inject_weight _ _ _ _ f hn ?_ (fun a ha => (pack_mem ..).mpr (hf a ha)) hi hw
  intro y hy
  obtain ⟨hb,hc⟩ := (pack_mem ..).mp hy
  exact OrderedRing.mul_nonneg (hv _ hb) (hu _ hc)

def side := [false,true]
def nonemptySubsets := [(true,false),(false,true),(true,true)]
def atom (x : K) (i : Bool) := if i then x else 1
def leafCost (x : K) (t : Bool × Bool) := atom x t.1 * atom x t.2
def half := pack side nonemptySubsets
def halfCost (x : K) (y : Bool × Bool × Bool) := leafCost x y.2
def deletionTags := pack half half
def delCost (x : K) (y : (Bool × Bool × Bool) × Bool × Bool × Bool) :=
  halfCost x y.1 * halfCost x y.2

theorem atom_nonneg (x : K) (hx : 0 < x) (i : Bool) : 0 ≤ atom x i := by
  cases i <;> simp [atom] <;> grind

theorem leaf_nonneg (x : K) (hx : 0 < x) (t : Bool × Bool) : 0 ≤ leafCost x t :=
  OrderedRing.mul_nonneg (atom_nonneg x hx _) (atom_nonneg x hx _)

theorem del_nonneg (x : K) (hx : 0 < x) (y) : 0 ≤ delCost x y :=
  OrderedRing.mul_nonneg (leaf_nonneg x hx _) (leaf_nonneg x hx _)

theorem deletion_mass (x : K) : (deletionTags.map (delCost x)).sum = 4*(2*x+x^2)^2 := by
  have h : (half.map (halfCost x)).sum = 2*(2*x+x^2) := by
    simp [half, halfCost, pack, nonemptySubsets, side, leafCost, atom]
    grind
  unfold deletionTags delCost
  rw [pack_weight half half (halfCost x) (halfCost x), h]
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem single_mass (x : K) : ((pack side side).map (leafCost x)).sum = (1+x)^2 := by
  simp [pack, side, leafCost, atom]
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem double_mass (x : K) : (side.map (atom x)).sum = 1+x := by
  simp [side,atom]
  grind

-- The first factor scales the source weight. For insertion this is x,
-- for erasure this is 1. Image weight v and tag cost u stay separate.
structure Coding (K W : Type) [Field K] [LE K]
    (t : List W) (u : W → K) (a s d : K) where
  src : List Nat
  dst : List Nat
  w : Nat → K
  v : Nat → K
  encode : Nat → Nat × W
  distinct : src.Nodup
  mass : (src.map w).sum = a*s
  target : (dst.map v).sum = d
  nonneg : ∀ b ∈ dst, 0 ≤ v b
  lands : ∀ i ∈ src, (encode i).1 ∈ dst ∧ (encode i).2 ∈ t
  inj : ∀ i ∈ src, ∀ j ∈ src, encode i = encode j → i = j
  pointwise : ∀ i ∈ src, w i ≤ v (encode i).1 * u (encode i).2

theorem Coding.bound {t : List W} {u : W → K} {a s d : K}
    (h : Coding K W t u a s d) (hu : ∀ c ∈ t, 0 ≤ u c) :
    a*s ≤ d * (t.map u).sum := by
  have hh := code_weight h.src h.dst t h.w h.v u h.encode h.distinct h.nonneg hu h.lands h.inj h.pointwise
  rwa [h.mass,h.target] at hh

theorem erasureBound {x s d : K} (hx : 0 < x)
    (h : Coding K _ deletionTags (delCost x) 1 s d) :
    s ≤ d * (4*(2*x+x^2)^2) := by
  have hb := h.bound fun c _ => del_nonneg x hx c
  rw [deletion_mass] at hb
  grind

theorem singleBound {x s d : K} (hx : 0 < x)
    (h : Coding K _ (pack side side) (leafCost x) x s d) :
    x*s ≤ d * (1+x)^2 := by
  have hb := h.bound fun c _ => leaf_nonneg x hx c
  rwa [single_mass] at hb

theorem doubleBound {x s d : K} (hx : 0 < x)
    (h : Coding K _ side (atom x) x s d) :
    x*s ≤ d * (1+x) := by
  have hb := h.bound fun c _ => atom_nonneg x hx c
  rwa [double_mass] at hb
#print axioms erasureBound
#print axioms singleBound
#print axioms doubleBound
end Cage
