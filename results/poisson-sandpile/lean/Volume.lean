import Detour

/-!
Complement volume for a transverse slice. Counts are lengths of explicit
duplicate-free lists. The lower bound uses cross multiplication in Nat.
-/

namespace Sandpile.Detour

variable {m L d d₁ d₂ r₁ r₂ T : Nat} {S A F : Family m} {x : Point m}

/-- A pass can escape with displacement at most one more than the diameter. -/
theorem Pass.escape_close {P : Point m → Prop} (D : Pass L P F)
    (b : Bounded L d F) (gx : Grid L x) (px : P x) :
    ∃ y, Safe L P F y ∧ Close (d + 1) x y := by
  by_cases hit : ∃ B, F B ∧ Inside B x
  · obtain ⟨B, f, h⟩ := hit
    have n := h.near gx
    obtain ⟨w, g⟩ := D.guard B f x n px
    have dim := D.dim
    have spare : ∃ i : Fin m, i ≠ w := by
      by_cases hw : w.val = 0
      · exact ⟨⟨1, by omega⟩, by intro e; have := congrArg Fin.val e; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, by intro e; exact hw (congrArg Fin.val e.symm)⟩
    obtain ⟨i, hi⟩ := spare
    refine ⟨_, D.safe_shift f n g hi, ?_⟩
    intro j
    have hj := h j
    have nj := near_shift (D.proper B f) n i j
    have bj := b B f j
    omega
  · refine ⟨x, ⟨gx, px, fun B f h => hit ⟨B, f, h⟩⟩, ?_⟩
    intro j
    omega

/-- First escape the large family, then preserve its exclusion in the small pass. -/
theorem Slice.escape_close (H : Slice L d₁ d₂ r₁ r₂ S A) (gx : Grid L x) :
    ∃ z, Safe L (Free A) S z ∧ Close (d₁ + d₂ + 2) x z := by
  obtain ⟨y, hy, xy⟩ := H.large_pass.escape_close H.large gx trivial
  obtain ⟨z, hz, yz⟩ := H.small_pass.escape_close H.small hy.1 hy.2.2
  refine ⟨z, hz, ?_⟩
  intro i
  have := xy i
  have := yz i
  omega

theorem Slice.escape_distance (H : Slice L d₁ d₂ r₁ r₂ S A)
    (hs : d₁ ≤ 2 * T) (ha : d₂ ≤ 2 * T) (gx : Grid L x) :
    ∃ z, Safe L (Free A) S z ∧ Close (4 * T + 2) x z := by
  obtain ⟨z, hz, xz⟩ := H.escape_close gx
  refine ⟨z, hz, ?_⟩
  intro i
  have := xz i
  omega

private def prepend (a : Nat) (x : Point m) : Point (m + 1) :=
  Fin.cases a x

private theorem prepend_injective {a b : Nat} {x y : Point m}
    (e : prepend a x = prepend b y) : a = b ∧ x = y := by
  constructor
  · simpa [prepend] using congrFun e 0
  · funext i
    simpa [prepend] using congrFun e i.succ

/-- All points of the grid, in lexicographic order. -/
def gridPoints (L : Nat) : (m : Nat) → List (Point m)
  | 0 => [fun _ => 0]
  | m + 1 => (List.range L).flatMap fun a => (gridPoints L m).map (prepend a)

private theorem length_pairs {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap fun a => ys.map (f a)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
      ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem length_gridPoints (L m : Nat) : (gridPoints L m).length = L ^ m := by
  induction m with
  | zero => simp [gridPoints]
  | succ m ih =>
    rw [gridPoints, length_pairs, List.length_range, ih, Nat.pow_succ, Nat.mul_comm]

private theorem nodup_rows {as : List Nat} {xs : List (Point m)}
    (ha : as.Nodup) (hx : xs.Nodup) :
    (as.flatMap fun a => xs.map (prepend a)).Nodup := by
  induction as with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hna, htail⟩ := List.nodup_cons.mp ha
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih htail, ?_⟩
    · exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun hne e => hne (prepend_injective e).2) hx)
    · intro u hu v hv e
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp hv
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
      exact hna ((prepend_injective e).1.symm ▸ hb)

theorem nodup_gridPoints (L m : Nat) : (gridPoints L m).Nodup := by
  induction m with
  | zero => simp [gridPoints]
  | succ m ih => exact nodup_rows List.nodup_range ih

theorem mem_gridPoints : x ∈ gridPoints L m ↔ Grid L x := by
  induction m with
  | zero =>
    have e : x = fun _ => 0 := funext fun i => Fin.elim0 i
    exact ⟨fun _ i => Fin.elim0 i, by simp [gridPoints, e]⟩
  | succ m ih =>
    rw [gridPoints, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      intro i
      cases i using Fin.cases with
      | zero => simpa [prepend] using List.mem_range.mp ha
      | succ j => simpa [prepend] using (ih.mp hy) j
    · intro h
      refine ⟨x 0, List.mem_range.mpr (h 0), List.mem_map.mpr
        ⟨fun i => x i.succ, ih.mpr (fun i => h i.succ), ?_⟩⟩
      funext i
      cases i using Fin.cases <;> simp [prepend]

/-- Clipped complement of the two families. No decidability of the family
predicates is required. -/
noncomputable def complementPoints (L : Nat) (S A : Family m) : List (Point m) := by
  classical
  exact (gridPoints L m).filter fun x => decide (Free A x ∧ Free S x)

theorem nodup_complementPoints (L : Nat) (S A : Family m) :
    (complementPoints L S A).Nodup := by
  unfold complementPoints
  exact List.Pairwise.filter _ (nodup_gridPoints L m)

theorem mem_complementPoints :
    x ∈ complementPoints L S A ↔ Safe L (Free A) S x := by
  classical
  simp only [complementPoints, List.mem_filter, mem_gridPoints, decide_eq_true_eq, Safe]

/-- Cardinality of the retained subset of the grid. -/
noncomputable def complementVolume (L : Nat) (S A : Family m) : Nat :=
  (complementPoints L S A).length

/-- With no exclusions (level zero) every grid point is retained. -/
theorem complementVolume_empty (L m : Nat) :
    complementVolume L (fun _ : Box m => False) (fun _ => False) = L ^ m := by
  classical
  unfold complementVolume complementPoints
  rw [List.filter_eq_self.mpr (by simp [Free]), length_gridPoints]

/-- Encoding offsets by adding R avoids signed coordinates. Decoding can
produce points outside the grid or repetitions, harmless for an upper bound. -/
private def decodeOffset (R : Nat) (y u : Point m) : Point m :=
  fun i => y i + u i - R

private theorem encode_close {R : Nat} {y : Point m} (h : Close R x y) :
    x ∈ (gridPoints (2 * R + 1) m).map (decodeOffset R y) := by
  refine List.mem_map.mpr ⟨fun i => x i + R - y i, mem_gridPoints.mpr ?_, ?_⟩
  · intro i
    have := h i
    dsimp
    omega
  · funext i
    have := h i
    dsimp [decodeOffset]
    omega

/-- Any sup-radius R cover of the grid by a finite list of centres. -/
theorem grid_cover_count {R : Nat} (centres : List (Point m))
    (cover : ∀ x, Grid L x → ∃ y, y ∈ centres ∧ Close R x y) :
    L ^ m ≤ centres.length * (2 * R + 1) ^ m := by
  have sub : gridPoints L m ⊆ centres.flatMap (fun y =>
      (gridPoints (2 * R + 1) m).map (decodeOffset R y)) := by
    intro x hx
    obtain ⟨y, hy, h⟩ := cover x (mem_gridPoints.mp hx)
    exact List.mem_flatMap.mpr ⟨y, hy, encode_close h⟩
  have bound := (nodup_gridPoints L m).length_le_of_subset sub
  rw [length_gridPoints, length_pairs, length_gridPoints] at bound
  exact bound

/-- Counting with the two actual diameter bounds. -/
theorem Slice.volume_bound (H : Slice L d₁ d₂ r₁ r₂ S A) :
    L ^ m ≤ complementVolume L S A * (2 * (d₁ + d₂ + 2) + 1) ^ m := by
  apply grid_cover_count (complementPoints L S A)
  intro x hx
  obtain ⟨z, hz, h⟩ := H.escape_close hx
  exact ⟨z, mem_complementPoints.mpr hz, h⟩

/-- Manuscript estimate for positive levels, in cross-multiplied form.
Here T denotes T₂. Both diameter bounds are at most 2T. -/
theorem Slice.complement_volume (H : Slice L d₁ d₂ r₁ r₂ S A)
    (hs : d₁ ≤ 2 * T) (ha : d₂ ≤ 2 * T) :
    L ^ m ≤ complementVolume L S A * (10 * T + 10) ^ m := by
  exact Nat.le_trans H.volume_bound
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m))

end Sandpile.Detour
