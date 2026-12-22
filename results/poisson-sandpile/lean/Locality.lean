import Packing

/-!
Locality on the grid of a single repair pass. The argument keeps each
candidate's set of marks fixed, including when two such sets have the same hull.
-/

namespace Sandpile.Packing

variable {d r D R N : Nat} {M M' A B : Region d} {x y : Point d}

private theorem nearSelf (s : Nat) (p : Point d) : Near s p p := by
  intro i
  omega

private theorem candidatePoint (h : Candidate M r R N A) :
    (∃ p, A p) ∧ 0 < N := by
  induction h with
  | single p _ pos => exact ⟨⟨p, rfl⟩, pos⟩
  | merge _ _ _ _ ih _ =>
    obtain ⟨⟨p, hp⟩, pos⟩ := ih
    exact ⟨⟨p, Or.inl hp⟩, pos⟩

/-- Distinct maximal sets with coincident hulls disqualify each other,
even at comparison radius zero. -/
theorem Maximal.same_hull_not_isolated
    (ha : Maximal M r R N A) (hb : Maximal M r R N B)
    (ne : A ≠ B) (same : Hull A = Hull B) :
    ¬ Isolated M r R N A ∧ ¬ Isolated M r R N B := by
  obtain ⟨p, hp⟩ := (candidatePoint ha.1).1
  have pa := inHull hp
  have pb : Hull B p := same ▸ pa
  exact ⟨fun h => ne (h.2 B hb ⟨p, p, pa, pb, nearSelf R p⟩),
         fun h => ne (h.2 A ha ⟨p, p, pb, pa, nearSelf R p⟩).symm⟩

private theorem hullSub (sub : Sub A B) (ha : Hull A y) : Hull B y := by
  intro i
  obtain ⟨a, b, ha', hb', lo, hi⟩ := ha i
  exact ⟨a, b, sub a ha', sub b hb', lo, hi⟩

/-- The same construction tree works whenever its leaves are still marked. -/
private theorem replay (h : Candidate M r R N A) (marks : Sub A M') :
    Candidate M' r R N A := by
  induction h with
  | single p _ pos => exact .single p (marks p rfl) pos
  | merge _ _ close cap ih ik =>
    exact .merge (ih fun p hp => marks p (Or.inl hp))
      (ik fun p hp => marks p (Or.inr hp)) close cap

/-- Agreement of the two input mark fields on a closed sup ball. -/
def AgreeOnBall (s : Nat) (x : Point d) (M M' : Region d) : Prop :=
  ∀ p, Near s x p → (M p ↔ M' p)

theorem AgreeOnBall.symm {s : Nat} (h : AgreeOnBall s x M M') :
    AgreeOnBall s x M' M := fun p hp => (h p hp).symm

variable (scale : 10 * D ≤ R) (agree : AgreeOnBall (10 * T N R) x M M')

include scale agree in
private theorem transferCandidate (xy : Near (9 * T N R) x y) (ay : Hull A y)
    (ha : Candidate M (10 * D) R N A) : Candidate M' (10 * D) R N A := by
  apply replay ha
  intro p hp
  have yp := pass_diameter scale ha ay (inHull hp)
  exact (agree p ((xy.add yp).mono (by omega))).mp (ha.marked hp)

-- Every proposed extension still has y in its hull. Its entire set of marks
-- therefore lies in the agreement ball, even when y itself is unmarked.
include scale agree in
private theorem transferMaximal (xy : Near (9 * T N R) x y) (ay : Hull A y)
    (ha : Maximal M (10 * D) R N A) : Maximal M' (10 * D) R N A := by
  refine ⟨transferCandidate scale agree xy ay ha.1, ?_⟩
  intro B hb sub
  exact ha.2 B (transferCandidate scale agree.symm xy (hullSub sub ay) hb) sub

include scale agree in
private theorem transferIsolated (xy : Near (7 * T N R) x y) (ay : Hull A y)
    (ha : Isolated M (10 * D) R N A) : Isolated M' (10 * D) R N A := by
  refine ⟨transferMaximal scale agree (xy.mono (by omega)) ay ha.1, ?_⟩
  intro B hb close
  obtain ⟨u, v, au, bv, uv⟩ := close
  have pos := (candidatePoint ha.1.1).2
  have hr : R ≤ T N R := by
    simpa [T] using Nat.mul_le_mul_right R (show 1 ≤ 3 * N by omega)
  have yu := pass_diameter scale ha.1.1 ay au
  have xv : Near (9 * T N R) x v := ((xy.add yu).add uv).mono (by omega)
  exact ha.2 B (transferMaximal scale agree.symm xv bv hb) ⟨u, v, au, bv, uv⟩

include scale agree in
/-- Testing isolation costs at most T to reach the contact point, R to cross
to the competing hull, and T to test every extension of that competitor. -/
theorem pass_isolated_local (xy : Near (7 * T N R) x y) (ay : Hull A y) :
    Isolated M (10 * D) R N A ↔ Isolated M' (10 * D) R N A :=
  ⟨transferIsolated scale agree xy ay, transferIsolated scale agree.symm xy ay⟩

include scale agree in
/-- The full family of isolated candidates whose hulls come within 2T
of the test point is determined by the inputs within 10T. -/
theorem pass_isolated_hulls_local :
    (fun A => Isolated M (10 * D) R N A ∧ ∃ y, Near (2 * T N R) x y ∧ Hull A y) =
    (fun A => Isolated M' (10 * D) R N A ∧ ∃ y, Near (2 * T N R) x y ∧ Hull A y) := by
  funext A
  apply propext
  constructor
  · rintro ⟨ha, y, xy, ay⟩
    exact ⟨(pass_isolated_local scale agree (xy.mono (by omega)) ay).mp ha, y, xy, ay⟩
  · rintro ⟨ha, y, xy, ay⟩
    exact ⟨(pass_isolated_local scale agree (xy.mono (by omega)) ay).mpr ha, y, xy, ay⟩

include scale agree in
/-- Membership in the union of isolated hulls at any nearby grid point. -/
theorem pass_isolated_hull_at_local (xy : Near (7 * T N R) x y) :
    (∃ A, Isolated M (10 * D) R N A ∧ Hull A y) ↔
    (∃ A, Isolated M' (10 * D) R N A ∧ Hull A y) := by
  constructor
  · rintro ⟨A, ha, ay⟩
    exact ⟨A, (pass_isolated_local scale agree xy ay).mp ha, ay⟩
  · rintro ⟨A, ha, ay⟩
    exact ⟨A, (pass_isolated_local scale agree xy ay).mpr ha, ay⟩

include scale agree in
/-- Carrying tests membership in the set of marks itself. -/
theorem pass_carried_local :
    Carried M (10 * D) R N x ↔ Carried M' (10 * D) R N x := by
  have mark := agree x (nearSelf _ x)
  have iso {A : Region d} (ax : A x) :=
    pass_isolated_local scale agree (nearSelf _ x) (inHull ax)
  constructor
  · rintro ⟨hx, outside⟩
    refine ⟨mark.mp hx, ?_⟩
    rintro ⟨A, ha, ax⟩
    exact outside ⟨A, (iso ax).mpr ha, ax⟩
  · rintro ⟨hx, outside⟩
    refine ⟨mark.mpr hx, ?_⟩
    rintro ⟨A, ha, ax⟩
    exact outside ⟨A, (iso ax).mp ha, ax⟩

end Sandpile.Packing
