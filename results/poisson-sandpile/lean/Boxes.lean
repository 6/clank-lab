import Std

/-!
Geometry of repair boxes. Take ι = Fin d for the d-dimensional lattice.
Coordinates of points are block indices. Plane sets are predicates on
original integer coordinates, not on block indices.
-/

namespace Sandpile.Boxes

variable {ι : Type} {κ : Type} {τ : Type}

abbrev Point (ι : Type) := ι → Int

structure Interval where
  lo : Int
  hi : Int
  ordered : lo ≤ hi

def Interval.Contains (I : Interval) (u : Int) : Prop := I.lo ≤ u ∧ u ≤ I.hi

abbrev Box (ι : Type) := ι → Interval

def Inside (B : Box ι) (x : Point ι) : Prop := ∀ i, (B i).Contains (x i)

/-- One lattice step in either direction on exactly the axis i. -/
def StepOn (x y : Point ι) (i : ι) : Prop :=
  (y i = x i - 1 ∨ y i = x i + 1) ∧ ∀ j, j ≠ i → y j = x j

def Neighbour (x y : Point ι) : Prop := ∃ i, StepOn x y i

variable {x y z : Point ι} {B : Box ι} {i j : ι}

theorem StepOn.bounds (h : StepOn x y i) (j : ι) :
    x j - 1 ≤ y j ∧ y j ≤ x j + 1 := by
  by_cases e : j = i
  · subst j
    have := h.1
    omega
  · rw [h.2 j e]
    omega

theorem StepOn.unique_axis (h : StepOn x y i) (g : StepOn x y j) :
    i = j := by
  by_cases e : i = j
  · exact e
  · have same := g.2 i e
    have move := h.1
    omega

/-- At a coordinate witnessing exclusion, every step into B changes
that coordinate. The interval then forces the sign of the step. -/
theorem inside_of_two_neighbours (hy : Neighbour x y) (hz : Neighbour x z)
    (hneq : y ≠ z) (iny : Inside B y) (inz : Inside B z) : Inside B x := by
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, hb⟩ := hz
  intro k
  by_cases hk : (B k).Contains (x k)
  · exact hk
  have ea : k = a := by
    by_cases e : k = a
    · exact e
    · exact (hk (ha.2 k e ▸ iny k)).elim
  have eb : k = b := by
    by_cases e : k = b
    · exact e
    · exact (hk (hb.2 k e ▸ inz k)).elim
  subst a
  subst b
  apply False.elim
  apply hneq
  funext l
  by_cases el : l = k
  · subst l
    have hyk := iny k
    have hzk := inz k
    have sy := ha.1
    have sz := hb.1
    unfold Interval.Contains at hk hyk hzk
    omega
  · exact (ha.2 l el).trans (hb.2 l el).symm

/-- Strict sup distance greater than r between distinct boxes. -/
def Separated (F : κ → Box ι) (r : Int) : Prop :=
  ∀ {a b}, a ≠ b → ∀ {u v}, Inside (F a) u → Inside (F b) v →
    ∃ i, u i + r < v i ∨ v i + r < u i

def Covered (F : κ → Box ι) (x : Point ι) : Prop := ∃ a, Inside (F a) x

def LostOn (F : κ → Box ι) (x : Point ι) (i : ι) : Prop :=
  ∃ y, StepOn x y i ∧ Covered F y

variable {F : κ → Box ι} {G : τ → Box ι} {r s : Int}

/-- At most one neighbour is lost to a separated family, even infinite. -/
theorem lost_unique (sep : Separated F r) (hr : 2 ≤ r) (out : ¬ Covered F x)
    (hy : Neighbour x y) (hz : Neighbour x z)
    (cy : Covered F y) (cz : Covered F z) : y = z := by
  obtain ⟨a, ya⟩ := cy
  obtain ⟨b, zb⟩ := cz
  by_cases e : a = b
  · subst b
    exact Classical.byContradiction fun ne =>
      out ⟨a, inside_of_two_neighbours hy hz ne ya zb⟩
  · obtain ⟨k, far⟩ := sep e ya zb
    obtain ⟨i, hi⟩ := hy
    obtain ⟨j, hj⟩ := hz
    have dy := hi.bounds k
    have dz := hj.bounds k
    omega

theorem lost_axis_unique (sep : Separated F r) (hr : 2 ≤ r) (out : ¬ Covered F x)
    (hi : LostOn F x i) (hj : LostOn F x j) : i = j := by
  obtain ⟨y, sy, cy⟩ := hi
  obtain ⟨z, sz, cz⟩ := hj
  have e := lost_unique sep hr out ⟨i, sy⟩ ⟨j, sz⟩ cy cz
  subst z
  exact sy.unique_axis sz

/-- The two passes can remove at most two distinct axes in total.
No separation between the two families is assumed. -/
theorem at_most_two_lost_axes (sf : Separated F r) (sg : Separated G s)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (outF : ¬ Covered F x) (outG : ¬ Covered G x)
    {k : ι} (hi : LostOn F x i ∨ LostOn G x i)
    (hj : LostOn F x j ∨ LostOn G x j) (hk : LostOn F x k ∨ LostOn G x k) :
    i = j ∨ i = k ∨ j = k := by
  rcases hi with fi | gi <;> rcases hj with fj | gj
  · exact .inl (lost_axis_unique sf hr outF fi fj)
  · rcases hk with fk | gk
    · exact .inr (.inl (lost_axis_unique sf hr outF fi fk))
    · exact .inr (.inr (lost_axis_unique sg hs outG gj gk))
  · rcases hk with fk | gk
    · exact .inr (.inr (lost_axis_unique sf hr outF fj fk))
    · exact .inr (.inl (lost_axis_unique sg hs outG gi gk))
  · exact .inl (lost_axis_unique sg hs outG gi gj)

/-! Plane incidence in blocks, including negative indices. -/

/-- The integer sites from n * k through n * (k + 1) - 1, inclusive. -/
def InBlock (n k t : Int) : Prop := n * k ≤ t ∧ t < n * (k + 1)

def Hits (n : Int) (H : Int → Prop) (k : Int) : Prop :=
  ∃ t, H t ∧ InBlock n k t

def Spaced (H : Int → Prop) (gap : Int) : Prop :=
  ∀ ⦃a b⦄, H a → H b → a < b → a + gap ≤ b

variable {n gap k l a b : Int} {H P : Int → Prop}

theorem Hits.mono (sub : ∀ t, P t → H t) (h : Hits n P k) : Hits n H k := by
  obtain ⟨t, ht, bt⟩ := h
  exact ⟨t, sub t ht, bt⟩

/-- Distinct indices in increasing order have disjoint, ordered site sets. -/
theorem InBlock.ordered (hn : 0 < n) (hkl : k < l)
    (ha : InBlock n k a) (hb : InBlock n l b) : a < b := by
  have h := Int.mul_le_mul_of_nonneg_left (show k + 1 ≤ l by omega)
    (show 0 ≤ n by omega)
  exact Int.lt_of_lt_of_le ha.2 (Int.le_trans h hb.1)

/-- One plane value at most in a site span of length at most the gap. -/
theorem plane_unique (sp : Spaced H gap) (ha : H a) (hb : H b)
    {u v : Int} (wa : u ≤ a ∧ a < v) (wb : u ≤ b ∧ b < v)
    (width : v - u ≤ gap) : a = b := by
  by_cases e : a < b
  · have := sp ha hb e
    omega
  by_cases f : b < a
  · have := sp hb ha f
    omega
  omega

/-- In particular the entire sweep interval has a unique target index
if its physical width fits in the gap and a target exists. -/
theorem target_unique (hn : 0 < n) (sp : Spaced H gap) {I : Interval}
    (width : n * (I.hi + 1 - I.lo) ≤ gap)
    (ck : I.Contains k) (cl : I.Contains l)
    (hk : Hits n H k) (hl : Hits n H l) : k = l := by
  obtain ⟨a, ha, ba⟩ := hk
  obtain ⟨b, hb, bb⟩ := hl
  have span : ∀ {m t}, I.Contains m → InBlock n m t →
      n * I.lo ≤ t ∧ t < n * (I.hi + 1) := by
    intro m t cm bt
    have nonneg : 0 ≤ n := by omega
    have left := Int.mul_le_mul_of_nonneg_left cm.1 nonneg
    have right := Int.mul_le_mul_of_nonneg_left
      (Int.add_le_add_right cm.2 1) nonneg
    exact ⟨Int.le_trans left bt.1, Int.lt_of_lt_of_le bt.2 right⟩
  rw [Int.mul_sub] at width
  have eq := plane_unique sp ha hb (span ck ba) (span cl bb) width
  by_cases e : k < l
  · have := InBlock.ordered hn e ba bb
    omega
  by_cases f : l < k
  · have := InBlock.ordered hn f bb ba
    omega
  omega

theorem no_adjacent_hits (hn : 0 < n) (sp : Spaced H gap) (wide : 2 * n ≤ gap)
    (hk : Hits n H k) : ¬ Hits n H (k + 1) := by
  intro hl
  let I : Interval := ⟨k, k + 1, by omega⟩
  have width : n * (I.hi + 1 - I.lo) ≤ gap := by
    rw [show I.hi + 1 - I.lo = 2 by dsimp [I]; omega, Int.mul_comm]
    exact wide
  have e := target_unique hn sp width (k := k) (l := k + 1)
    (by simp [Interval.Contains, I]; omega) (by simp [Interval.Contains, I]; omega) hk hl
  omega

/-- A block step removes an incidence on its axis and preserves all others. -/
theorem step_incidence (hn : 0 < n) (sp : Spaced H gap) (wide : 2 * n ≤ gap)
    (step : StepOn x y i) (hx : Hits n H (x i)) :
    ¬ Hits n H (y i) ∧ ∀ j, j ≠ i → (Hits n H (y j) ↔ Hits n H (x j)) := by
  constructor
  · intro hy
    rcases step.1 with em | ep
    · apply no_adjacent_hits hn sp wide hy
      rwa [show y i + 1 = x i by omega]
    · exact no_adjacent_hits hn sp wide hx (ep ▸ hy)
  · intro j hj
    rw [step.2 j hj]

/-! Pad the hull, then make a single optional extension on each side. -/

def Interval.pad (I : Interval) (radius : Nat) : Interval :=
  ⟨I.lo - radius, I.hi + radius, by have := I.ordered; omega⟩

open scoped Classical in
noncomputable def Interval.align (I : Interval) (hit : Int → Prop) : Interval where
  lo := if hit (I.lo - 1) then I.lo - 1 else I.lo
  hi := if hit (I.hi + 1) then I.hi + 1 else I.hi
  ordered := by
    have := I.ordered
    split <;> split <;> omega

def Interval.Aligned (I : Interval) (hit : Int → Prop) : Prop :=
  ¬ hit (I.lo - 1) ∧ ¬ hit (I.hi + 1)

/-- No second extension is necessary, even if both ends were extended. -/
theorem Interval.align_aligned (I : Interval) {hit : Int → Prop}
    (isolated : ∀ k, hit k → ¬ hit (k + 1)) :
    (I.align hit).Aligned hit := by
  unfold Aligned align
  dsimp only
  constructor
  · split
    · next h =>
        intro h'
        apply isolated _ h'
        rwa [show I.lo - 1 - 1 + 1 = I.lo - 1 by omega]
    · assumption
  · split
    · next h => exact isolated _ h
    · assumption

theorem Interval.align_bounds (I : Interval) (hit : Int → Prop) :
    I.lo - 1 ≤ (I.align hit).lo ∧ (I.align hit).lo ≤ I.lo ∧
    I.hi ≤ (I.align hit).hi ∧ (I.align hit).hi ≤ I.hi + 1 := by
  unfold align
  dsimp only
  split <;> split <;> omega

/-- A step into an aligned rectangle from outside cannot start at a hit. -/
theorem no_entry_on_hit {hit : Int → Prop} (aligned : (B i).Aligned hit)
    (out : ¬ Inside B x) (hx : hit (x i)) (step : StepOn x y i) :
    ¬ Inside B y := by
  intro inside
  apply out
  intro j
  by_cases e : j = i
  · subst j
    have low : x i ≠ (B i).lo - 1 := fun h => aligned.1 (h ▸ hx)
    have high : x i ≠ (B i).hi + 1 := fun h => aligned.2 (h ▸ hx)
    have hy := inside i
    have := step.1
    unfold Interval.Contains at hy ⊢
    omega
  · rw [← step.2 j e]
    exact inside j

/-- The input is the hull. Use radius = R / 5 for the repair pass. -/
noncomputable def expand (radius : Nat) (n : Int) (H : Int → Prop)
    (B : Box ι) : Box ι :=
  fun i => ((B i).pad radius).align (Hits n H)

variable {radius : Nat}

theorem expand_aligned (hn : 0 < n) (sp : Spaced H gap) (wide : 2 * n ≤ gap)
    (radius : Nat) (B : Box ι) (i : ι) :
    (expand radius n H B i).Aligned (Hits n H) :=
  Interval.align_aligned _ (fun _ => no_adjacent_hits hn sp wide)

/-- A family aligned to H protects every axis incident to a subset P of H.
In particular take H = H_{j+1} and P = H_p with p ≥ j+1. -/
theorem no_loss_on_hit (hn : 0 < n) (sp : Spaced H gap) (wide : 2 * n ≤ gap)
    (sub : ∀ t, P t → H t) (hx : Hits n P (x i))
    (out : ¬ Covered (fun a => expand radius n H (F a)) x) :
    ¬ LostOn (fun a => expand radius n H (F a)) x i := by
  rintro ⟨y, step, a, inside⟩
  exact no_entry_on_hit (expand_aligned hn sp wide radius (F a) i)
    (fun h => out ⟨a, h⟩) (hx.mono sub) step inside

/-- Both neighbours of every required doubled axis avoid both passes.
The next scale N gives the note's spacing 50 * N. -/
theorem doubled_axis_survives {N : Int} {radius' : Nat}
    (hn : 0 < n) (scale : n ≤ N) (sp : Spaced H (50 * N))
    (sub : ∀ t, P t → H t) (hx : Hits n P (x i))
    (outF : ¬ Covered (fun a => expand radius n H (F a)) x)
    (outG : ¬ Covered (fun b => expand radius' n H (G b)) x)
    (step : StepOn x y i) :
    ¬ Covered (fun a => expand radius n H (F a)) y ∧
    ¬ Covered (fun b => expand radius' n H (G b)) y := by
  have wide : 2 * n ≤ 50 * N := by omega
  exact ⟨fun cy => no_loss_on_hit hn sp wide sub hx outF ⟨y, step, cy⟩,
         fun cy => no_loss_on_hit hn sp wide sub hx outG ⟨y, step, cy⟩⟩

/-! Transfer the hull separation to the actual repair boxes. -/

theorem expand_contains_pad (h : Inside (fun i => (B i).pad radius) x)
    (n : Int) (H : Int → Prop) : Inside (expand radius n H B) x := by
  intro i
  obtain ⟨_, left, right, _⟩ := ((B i).pad radius).align_bounds (Hits n H)
  exact ⟨Int.le_trans left (h i).1, Int.le_trans (h i).2 right⟩

/-- Clamp each coordinate to the original hull. Each displacement costs
at most the padding plus one optional index. -/
theorem near_hull (h : Inside (expand radius n H B) x) :
    ∃ u, Inside B u ∧ ∀ i, x i - (radius + 1 : Int) ≤ u i ∧
      u i ≤ x i + (radius + 1 : Int) := by
  refine ⟨fun i => max (B i).lo (min (x i) (B i).hi), ?_, ?_⟩
  · intro i
    have := (B i).ordered
    unfold Interval.Contains
    dsimp only
    omega
  · intro i
    have hx := h i
    have bd := ((B i).pad radius).align_bounds (Hits n H)
    have ord := (B i).ordered
    unfold Interval.Contains expand at hx
    unfold Interval.pad at hx bd
    dsimp only at hx bd ⊢
    omega

theorem expand_separated (sep : Separated F r)
    (margin : s + 2 * (radius + 1 : Int) ≤ r) (n : Int) (H : Int → Prop) :
    Separated (fun a => expand radius n H (F a)) s := by
  intro a b ne x y hx hy
  obtain ⟨u, hu, du⟩ := near_hull hx
  obtain ⟨v, hv, dv⟩ := near_hull hy
  obtain ⟨i, hi⟩ := sep ne hu hv
  refine ⟨i, ?_⟩
  have distU := du i
  have distV := dv i
  omega

/-- For integer distances, strict separation above floor(R/2) is
equivalent to strict separation above R/2. -/
theorem repair_separated {R : Nat} (large : 20 ≤ R) (sep : Separated F R)
    (n : Int) (H : Int → Prop) :
    Separated (fun a => expand (R / 5) n H (F a)) (R / 2 : Nat) :=
  expand_separated sep (by omega) n H

theorem repair_lost_unique {R : Nat} (large : 20 ≤ R) (sep : Separated F R)
    (out : ¬ Covered (fun a => expand (R / 5) n H (F a)) x)
    (hy : Neighbour x y) (hz : Neighbour x z)
    (cy : Covered (fun a => expand (R / 5) n H (F a)) y)
    (cz : Covered (fun a => expand (R / 5) n H (F a)) z) : y = z :=
  lost_unique (repair_separated large sep n H) (by omega) out hy hz cy cz

end Sandpile.Boxes
