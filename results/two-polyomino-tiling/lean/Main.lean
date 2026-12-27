import Challenge
import Reduction

/-!
# The theorems

The definitions of `Challenge.lean` are compared with those used in the proof, and the two statements follow.
-/

namespace TwoPolyominoes

theorem isCopy_iff (K t : Set (ℤ × ℤ)) :
    IsCopy K t ↔ _root_.Copy (fun x y => (x, y) ∈ K) (fun x y => (x, y) ∈ t) := by
  constructor
  · rintro ⟨g, ⟨e, f, u, v, he, hf, h⟩, rfl⟩
    have key : ∃ i : Iso, ∀ x y, g (x, y) = (i.X x y, i.Y x y) := by
      rcases h with h | h
      · refine ⟨⟨false, decide (e = 1), decide (f = 1), u, v⟩, fun x y => ?_⟩
        rw [h]
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp [Iso.X, Iso.Y, sgn] <;> omega
      · refine ⟨⟨true, decide (e = 1), decide (f = 1), u, v⟩, fun x y => ?_⟩
        rw [h]
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp [Iso.X, Iso.Y, sgn] <;> omega
    obtain ⟨i, hi⟩ := key
    refine ⟨i, fun x y => ⟨?_, ?_⟩⟩
    · rintro ⟨⟨p, q⟩, hK, hg⟩
      rw [hi, Prod.mk.injEq] at hg
      exact ⟨p, q, hK, hg.1, hg.2⟩
    · rintro ⟨p, q, hK, hx, hy⟩
      exact ⟨(p, q), hK, by rw [hi, hx, hy]⟩
  · rintro ⟨i, h⟩
    refine ⟨fun c => (i.X c.1 c.2, i.Y c.1 c.2), ?_, ?_⟩
    · obtain ⟨sw, ex, ey, u, v⟩ := i
      refine ⟨if ex then 1 else -1, if ey then 1 else -1, u, v, by cases ex <;> simp, by cases ey <;> simp, ?_⟩
      cases sw
      · left; intro x y
        cases ex <;> cases ey <;> simp [Iso.X, Iso.Y, sgn] <;> omega
      · right; intro x y
        cases ex <;> cases ey <;> simp [Iso.X, Iso.Y, sgn] <;> omega
    · ext ⟨x, y⟩
      refine (h x y).trans ⟨?_, ?_⟩
      · rintro ⟨p, q, hK, hx, hy⟩
        exact ⟨(p, q), hK, by simp only [hx, hy]⟩
      · rintro ⟨⟨p, q⟩, hK, hg⟩
        rw [Prod.mk.injEq] at hg
        exact ⟨p, q, hK, hg.1, hg.2⟩

theorem tileThePlane_iff (K L : Set (ℤ × ℤ)) :
    TileThePlane K L ↔ TilePlane (fun x y => (x, y) ∈ K) (fun x y => (x, y) ∈ L) := by
  constructor
  · rintro ⟨F, hF, cov⟩
    refine ⟨fun t => {c : ℤ × ℤ | t c.1 c.2} ∈ F, fun t ht => ?_, fun x y => ?_⟩
    · exact (hF _ ht).imp (isCopy_iff K _).1 (isCopy_iff L _).1
    · obtain ⟨t, ⟨ht, hc⟩, u⟩ := cov (x, y)
      refine ⟨fun a b => (a, b) ∈ t, ⟨ht, hc⟩, fun t' h1 h2 => ?_⟩
      have e : {c : ℤ × ℤ | t' c.1 c.2} = t := u _ ⟨h1, h2⟩
      funext a b
      rw [← e]; rfl
  · rintro ⟨F, hF, cov⟩
    refine ⟨{t | F fun x y => (x, y) ∈ t}, fun t ht => ?_, ?_⟩
    · exact (hF _ ht).imp (isCopy_iff K t).2 (isCopy_iff L t).2
    · rintro ⟨x, y⟩
      obtain ⟨t, ⟨ht, hc⟩, u⟩ := cov x y
      refine ⟨{c : ℤ × ℤ | t c.1 c.2}, ⟨ht, hc⟩, ?_⟩
      rintro t' ⟨h1, h2⟩
      have e := u _ h1 h2
      ext ⟨a, b⟩
      exact iff_of_eq (congrFun (congrFun e a) b)

theorem cells_eq (P : List (ℕ × ℕ)) : (fun x y => (x, y) ∈ cells P) = TwoPoly.cellSet P := by
  funext x y
  simp [cells, TwoPoly.cellSet, Prod.ext_iff]

/-- The tilings of `Challenge.lean` are those of the proof. -/
theorem tile_iff (P Q : List (ℕ × ℕ)) :
    TileThePlane (cells P) (cells Q) ↔ TilePlane (TwoPoly.cellSet P) (TwoPoly.cellSet Q) := by
  rw [tileThePlane_iff, cells_eq, cells_eq]

/-- If Wang tiling is undecidable, no algorithm decides, for every connected polyomino `P`, whether copies of `P` and of
the letter I tile the plane. -/
theorem oneGiven_of_wang (berger : ¬ ComputablePred LeanWang.TilesPlane) : OneGiven := by
  rintro ⟨d, hd, H⟩
  refine TwoPoly.two_of_wang berger ⟨d, hd, fun P hP => ?_⟩
  exact (H P hP).trans (tile_iff P letterI)

/-- If Wang tiling is undecidable, no algorithm decides, for every two connected polyominoes, whether their copies tile
the plane. -/
theorem bothGiven_of_wang (berger : ¬ ComputablePred LeanWang.TilesPlane) : BothGiven := by
  rintro ⟨d, hd, H⟩
  refine TwoPoly.pair_of_wang berger ⟨d, hd, fun P Q hP hQ => ?_⟩
  exact (H P Q hP hQ).trans (tile_iff P Q)

/-- **With one tile fixed.**  The undecidability of Wang tiling is taken from the library `lean-wang`. -/
theorem oneGiven : OneGiven := oneGiven_of_wang LeanWang.domino_problem_undecidable

/-- **With both tiles given.** -/
theorem bothGiven : BothGiven := bothGiven_of_wang LeanWang.domino_problem_undecidable

/-- `oneGiven_of_wang` with the conclusion written out. -/
theorem oneGiven_explicit_of_wang (berger : ¬ ComputablePred LeanWang.TilesPlane) :
    ¬ ∃ d : List (ℕ × ℕ) → Bool, Computable d ∧
      ∀ P, IsPolyomino P → (d P = true ↔ TileThePlane (cells P) (cells letterI)) :=
  oneGiven_of_wang berger

/-- `bothGiven_of_wang` with the conclusion written out. -/
theorem bothGiven_explicit_of_wang (berger : ¬ ComputablePred LeanWang.TilesPlane) :
    ¬ ∃ d : List (ℕ × ℕ) × List (ℕ × ℕ) → Bool, Computable d ∧
      ∀ P Q, IsPolyomino P → IsPolyomino Q → (d (P, Q) = true ↔ TileThePlane (cells P) (cells Q)) :=
  bothGiven_of_wang berger

end TwoPolyominoes
