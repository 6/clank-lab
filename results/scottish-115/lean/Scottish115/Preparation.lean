import Scottish115.Segments

/-! From one long cyclic model with thin equivariant tubes to the comparison
and arbitrary-width models in Prepare. -/

noncomputable section
namespace Scottish115

abbrev Mark (p q : S3) := {x : S3 // x = p ∨ x = q}

instance (p q : S3) : CompactSpace (Mark p q) := by
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_eq continuous_id continuous_const).union
    (isClosed_eq continuous_id continuous_const) |>.isCompact

abbrev Disk := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
abbrev Slice (p q : S3) := Mark p q × Disk

/-- One finite choice of the geometry *before* the change of time.
There are no perturbation tolerances, next-stage models or maps G in this input. -/
def LongTubes : Prop :=
  ∀ (p q : S3) (f : S3 ≃ₜ S3) (r : ℝ), 0 < r → r < 1/10 → Good p q f r →
    ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (P : ℝ) (T : S3 ≃ₜ S3) (A : Tubes T P (Slice p q)),
      8*(N:ℝ) + 32 < P ∧ Model T ∧ D T f < r ∧ (∀ x b, Hits T x b N (ε/4)) ∧
      A.Marked p ∧ A.Marked q ∧ A.Near p q r ∧ A.Slip N (min r (ε/4))

theorem prepare_of_long_tubes (geom : LongTubes) : Prepare := by
  intro p q f r hr hr' hgood K _ hK ε hε
  obtain ⟨N, P, T, A, hl, model, hTf, hits, mp, mq, hn, slip⟩ :=
    geom p q f r hr hr' hgood ε hε
  have hP : 32 < P := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hδ : 0 < min r (ε/4) := lt_min hr (by linarith)
  obtain ⟨G, hG⟩ := A.make_fast hP
  have hGT := (lt_min_iff.mp (hG.dist_lt hP hδ slip)).1
  refine ⟨G, A.central, N, A.central_closed, hG.avoids hl (hn.disjoint hr hK),
    hG.hits hP hδ slip (min_le_right _ _) hits, fun t ht => ?_⟩
  obtain ⟨d, hd, sp⟩ := mp.small_path hP ht
  obtain ⟨e, he, sq⟩ := mq.small_path hP ht
  obtain ⟨a, ha, h⟩ := exists_between
    (lt_min (show (0:ℝ) < 1/4 by norm_num) (lt_min hd he))
  obtain ⟨ha', hde⟩ := lt_min_iff.mp h
  obtain ⟨had, hae⟩ := lt_min_iff.mp hde
  obtain ⟨B, hB⟩ := A.make_slow hP ha ha'
  obtain ⟨hBG, agree⟩ := Tubes.comparison hP hr hn ha ha' hG hB
  refine ⟨conjugate T B, ⟨model.conjugate B, sp _ ha ha' had _ hB, sq _ ha ha' hae _ hB⟩,
    ?_, agree⟩
  unfold D at hBG hGT hTf ⊢
  linarith [dist_triangle (pair (conjugate T B)) (pair G) (pair T),
    dist_triangle (pair (conjugate T B)) (pair T) (pair f)]

end Scottish115
