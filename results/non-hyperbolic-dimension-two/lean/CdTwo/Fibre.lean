import CdTwo.Univ
import CdTwo.Level

/-!
The kernel `N` of the height homomorphism acts on the universal cover, and the level sets give it a
finite presentation and a finite exact complex. This holds for any finite based complex
whose links have cone data.

`CAT0Input` is the first of the cited theorems: a connected, simply connected cube complex whose
links are flag simplicial complexes is CAT(0), hence contractible. In Bridson and Haefliger, Theorem
II.5.20 gives non-positive curvature, I.7.50 completeness, Theorem II.4.1 the CAT(0) condition,
and II.1.5 contractibility. It is used as a hypothesis, never as an axiom.
-/

open Finset

namespace CdTwo

/-- Links are flag simplicial complexes, for complexes with three colours. `η` says which end of each
edge is the vertex in question. Two squares with the same two edges there are equal, and three
squares that pairwise share edges there are faces of exactly one cube. -/
structure Flag (X : Cx (Fin 3)) : Prop where
  sq : ∀ (η : Fin 3 → Bool) i j c c', i ≠ j → X.col c = {i, j} → X.col c' = {i, j} →
    X.d (η i) i c = X.d (η i) i c' → X.d (η j) j c = X.d (η j) j c' → c = c'
  cube : ∀ (η : Fin 3 → Bool) (q : Fin 3 → X.Cube), (∀ i, X.col (q i) = univ.erase i) →
    (∀ i j, i ≠ j → X.d (η j) j (q i) = X.d (η i) i (q j)) →
    ∃! t, X.col t = univ ∧ ∀ i, X.d (η i) i t = q i

/-- Flag links lift to coverings. -/
theorem Flag.pull {Y X : Cx (Fin 3)} (p : Y.Cover X) (h : Flag X) : Flag Y where
  sq := by
    intro η i j c c' hij hc hc' h1 h2
    have mi : i ∈ Y.col c := by simp [hc]
    have mj : j ∈ Y.col c := by simp [hc]
    have mi' : i ∈ Y.col c' := by simp [hc']
    have mj' : j ∈ Y.col c' := by simp [hc']
    refine p.uniq (η i) i c c' mi (h.sq η i j _ _ hij (by rw [p.col, hc]) (by rw [p.col, hc'])
      ?_ ?_) h1
    · rw [← p.d _ i c mi, ← p.d _ i c' mi', h1]
    · rw [← p.d _ j c mj, ← p.d _ j c' mj', h2]
  cube := by
    intro η q hq hc
    have m : ∀ i j, i ≠ j → j ∈ Y.col (q i) := fun i j hij => by rw [hq]; simp [hij.symm]
    obtain ⟨t, ⟨ht, hf⟩, hu⟩ := h.cube η (fun i => p.f (q i)) (fun i => by rw [p.col, hq])
      (fun i j hij => by rw [← p.d _ j _ (m i j hij), ← p.d _ i _ (m j i hij.symm), hc i j hij])
    obtain ⟨t', h1, h2⟩ := p.lift (η 0) 0 t (q 0) (by rw [ht]; simp) (hf 0).symm
    have hct : Y.col t' = univ := by rw [← p.col, h1, ht]
    have mt : ∀ i, i ∈ Y.col t' := fun i => by rw [hct]; simp
    have hf' : ∀ i, Y.d (η i) i t' = q i := by
      intro i
      by_cases hi : i = 0
      · subst hi; exact h2
      · refine p.uniq (η 0) 0 _ _ ?_ ?_ ?_
        · rw [Y.col_d _ _ _ (mt i), hct]; simp [Ne.symm hi]
        · rw [p.d _ i _ (mt i), h1, hf]
        · rw [Y.d_comm _ _ 0 i _ (mt 0) (mt i) (Ne.symm hi), h2, hc 0 i (Ne.symm hi)]
    refine ⟨t', ⟨hct, hf'⟩, ?_⟩
    rintro t'' ⟨h3, h4⟩
    have mt'' : ∀ i, i ∈ Y.col t'' := fun i => by rw [h3]; simp
    refine p.uniq (η 0) 0 _ _ (mt'' 0) ?_ ((h4 0).trans h2.symm)
    rw [h1]
    exact hu _ ⟨by rw [p.col, h3], fun i => by rw [← p.d _ i _ (mt'' i), h4 i]⟩

/-- **Cited input I1.** A nonempty, connected, simply connected cube complex of dimension at most
three with flag links has the homology of a point (Bridson and Haefliger, II.5.20, I.7.50, II.4.1 and
II.1.5 together). -/
def CAT0Input : Prop :=
  ∀ Y : CubeCx (Fin 3), (∃ v, Y.col v = ∅) → Y.Conn Set.univ → Y.LoopFree Set.univ →
    Flag Y.cx → Y.Acyclic

namespace Based

section act

variable {ι : Type} [LinearOrder ι] {X : Cx ι} (B : Based X)

/-- The deck group acts by left multiplication. -/
noncomputable instance : MulAction B.H B.U.Cube where
  smul a p := (p.1, a * p.2)
  one_smul p := Prod.ext rfl (one_mul p.2)
  mul_smul a b p := Prod.ext rfl (mul_assoc a b p.2)

lemma smul_eq (a : B.H) (p : B.U.Cube) : a • p = (p.1, a * p.2) := rfl

/-- The kernel of the height homomorphism. -/
noncomputable abbrev N := B.φ.ker

lemma acts : B.U.Acts B.N where
  col _ _ := rfl
  d n ε i p _ := by
    refine Prod.ext rfl ?_
    show (if ε then (n : B.H) * p.2 * B.g _ else (n : B.H) * p.2) =
      (n : B.H) * (if ε then p.2 * B.g _ else p.2)
    cases ε
    · rfl
    · exact mul_assoc _ _ _
  ht n p := by
    show Multiplicative.toAdd (B.φ ((n : B.H) * p.2)) + _ = _
    rw [map_mul, MonoidHom.mem_ker.mp n.2, one_mul]; rfl
  free n p _ h := by
    have h : (n : B.H) * p.2 = p.2 := congrArg Prod.snd h
    exact Subtype.ext (mul_eq_right.mp h)

/-- Orbits of `N` are classified by the cube below and the height. -/
lemma orbit_eq {p p' : B.U.Cube} :
    (MulAction.orbitRel B.N B.U.Cube) p p' ↔ p.1 = p'.1 ∧ B.φ p.2 = B.φ p'.2 := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨rfl, ?_⟩
    show B.φ ((n : B.H) * p'.2) = _
    rw [map_mul, MonoidHom.mem_ker.mp n.2, one_mul]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨p.2 * p'.2⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, h2, mul_inv_cancel]⟩, ?_⟩
    refine Prod.ext h1.symm ?_
    show p.2 * p'.2⁻¹ * p'.2 = p.2
    group

lemma slab_finite [Finite X.Cube] (a b : ℤ) :
    (Quotient.mk (MulAction.orbitRel B.N B.U.Cube) '' B.U.slab a b).Finite := by
  let F : B.U.Cube → X.Cube × ℤ := fun p => (p.1, Multiplicative.toAdd (B.φ p.2))
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ c, |B.pot (B.lv c)| ≤ m := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun c => |B.pot (B.lv c)|).bddAbove
    exact ⟨m, fun c => hm ⟨c, rfl⟩⟩
  have hS : (F '' B.U.slab a b).Finite := by
    refine ((Set.finite_univ (α := X.Cube)).prod (Set.finite_Icc (a - m) (b + m))).subset ?_
    rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    have h1 : a ≤ Multiplicative.toAdd (B.φ p.2) + B.pot (B.lv p.1) := h1
    have h2 : Multiplicative.toAdd (B.φ p.2) + B.pot (B.lv p.1) + ((X.col p.1).card : ℤ) ≤ b := h2
    have := abs_le.mp (hm p.1)
    refine ⟨trivial, ?_, ?_⟩
    · show a - m ≤ Multiplicative.toAdd (B.φ p.2); omega
    · show Multiplicative.toAdd (B.φ p.2) ≤ b + m; omega
  refine Set.Finite.of_finite_image (f := fun o => Quotient.liftOn o F fun p p' h => ?_) ?_ ?_
  · obtain ⟨h1, h2⟩ := B.orbit_eq.mp h
    exact Prod.ext h1 (congrArg Multiplicative.toAdd h2)
  · rw [Set.image_image]; exact hS
  · rintro _ ⟨p, -, rfl⟩ _ ⟨p', -, rfl⟩ h
    have h : F p = F p' := h
    exact Quotient.sound (B.orbit_eq.mpr
      ⟨congrArg (Prod.fst : X.Cube × ℤ → _) h,
        Multiplicative.toAdd.injective (congrArg (Prod.snd : X.Cube × ℤ → _) h)⟩)

end act

variable {X : Cx (Fin 3)} (B : Based X)

/-- The universal cover is acyclic. -/
theorem acyclic (I1 : CAT0Input) (hf : Flag X) : B.U.Acyclic :=
  I1 B.U ⟨(B.b, 1), B.b_col⟩ B.conn B.loopFree (hf.pull B.proj)

/-- **The fibre group.** `N` is finitely presented, and the crossing cubes at any level form an
exact complex. -/
theorem fibre (I1 : CAT0Input) (hf : Flag X) [Finite X.Cube] (D : ∀ ε, ConeData X ε) (t : ℤ) :
    Group.IsFinitelyPresented B.N ∧
    ∀ x ∈ B.U.on (B.U.cross t), B.U.lbd t x = 0 → B.U.laug x = 0 →
      ∃ y ∈ B.U.on (B.U.cross t), B.U.lbd t y = x := by
  refine CubeCx.morse (B.acyclic I1 hf) B.loopFree
    (fun ε => ((D ε).pull B.proj).linkExact) (fun ε => ((D ε).pull B.proj).linkLoopFree)
    ⟨(B.b, 1), B.b_col⟩ B.acts B.slab_finite t

end Based
end CdTwo
