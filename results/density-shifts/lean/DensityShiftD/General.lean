import DensityShiftD.Defs

/-!
# The general definition of sofic reduces to the nearest-neighbour one, in `ℤ^d`
-/

namespace DensityShiftD

variable {d : ℕ}

/-- The window `[-R,R]^d`. -/
def window (d R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R

lemma mem_window {R : ℕ} {e : Fin d → ℤ} :
    e ∈ window d R ↔ ∀ i, -(R : ℤ) ≤ e i ∧ e i ≤ R := by
  simp only [window, Fintype.mem_piFinset, Finset.mem_Icc]

lemma exists_window (s : Finset (Fin d → ℤ)) : ∃ R : ℕ, s ⊆ window d R := by
  refine ⟨s.sup (fun e => ∑ i, (e i).natAbs), fun e he => ?_⟩
  have := Finset.le_sup (f := fun e : Fin d → ℤ => ∑ i, (e i).natAbs) he
  rw [mem_window]
  intro i
  have h2 := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  omega

theorem IsSoficGeneral.isSofic {S : Set (Config d)} (h : IsSoficGeneral S) : IsSofic S := by
  classical
  obtain ⟨A, hA, F, hF, D, Φ, rfl⟩ := h
  obtain ⟨R, hR⟩ := exists_window (D ∪ hF.toFinset.biUnion (fun p => p.1))
  have hD : ∀ e ∈ D, e ∈ window d R := fun e he => hR (Finset.mem_union_left _ he)
  have hFR : ∀ p ∈ F, ∀ e ∈ p.1, e ∈ window d R := fun p hp e he =>
    hR (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hF.mem_toFinset.2 hp, he⟩))
  -- letters: patterns on the window with no forbidden pattern at the centre
  let B := {b : window d R → A // ∀ p ∈ F, ¬ ∀ e, ∀ he : e ∈ p.1, ∀ hw : e ∈ window d R,
    b ⟨e, hw⟩ = p.2 e}
  let T : Fin d → B → B → Prop := fun i b b' =>
    ∀ e, ∀ h1 : e ∈ window d R, ∀ h2 : e + Pi.single i 1 ∈ window d R,
      b.1 ⟨e + Pi.single i 1, h2⟩ = b'.1 ⟨e, h1⟩
  refine ⟨B, inferInstance, T, fun b => Φ (fun e => b.1 ⟨e.1, hD _ e.2⟩), ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun z => ⟨fun e => y (z + e.1), fun p hp hh => hy z p hp fun e he =>
      hh e he (hFR p hp e he)⟩, ?_, rfl⟩
    intro i z e h1 h2
    change y _ = y _
    congr 1; rw [add_right_comm, add_assoc]
  · rintro ⟨y, hH, rfl⟩
    have h0 : (0 : Fin d → ℤ) ∈ window d R := by rw [mem_window]; simp
    let u : (Fin d → ℤ) → A := fun z => (y z).1 ⟨0, h0⟩
    -- the letters are read off from the centre
    have hx : ∀ n : ℕ, ∀ e z : Fin d → ℤ, ∑ i, (e i).natAbs = n →
        ∀ hw : e ∈ window d R, (y z).1 ⟨e, hw⟩ = u (z + e) := by
      intro n
      induction n with
      | zero =>
        intro e z he hw
        obtain rfl : e = 0 := by
          ext i
          have := (Finset.sum_eq_zero_iff.1 he) i (Finset.mem_univ i)
          simpa using this
        simp only [add_zero]; rfl
      | succ n ih =>
        intro e z he hw
        have hw' := mem_window.1 hw
        obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
          by_contra hc; push Not at hc; simp [hc] at he
        have hsum : ∀ e' : Fin d → ℤ, (∀ j, j ≠ i → e' j = e j) →
            (e' i).natAbs + 1 = (e i).natAbs → ∑ j, (e' j).natAbs = n := by
          intro e' h1 h2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
          rw [Finset.sum_congr rfl (g := fun j => (e j).natAbs)
            (fun j hj => by rw [h1 j (Finset.ne_of_mem_erase hj)])]
          omega
        have hoff : ∀ (c : ℤ) j, j ≠ i → (e + Pi.single i c : Fin d → ℤ) j = e j :=
          fun c j hj => by simp [Pi.single_eq_of_ne hj]
        have hon : ∀ c : ℤ, (e + Pi.single i c : Fin d → ℤ) i = e i + c := fun c => by simp
        have hwin : ∀ c : ℤ, -(R : ℤ) ≤ e i + c → e i + c ≤ R →
            e + Pi.single i c ∈ window d R := by
          intro c h1 h2
          rw [mem_window]; intro j
          by_cases hj : j = i
          · subst hj; rw [hon]; exact ⟨h1, h2⟩
          · rw [hoff c j hj]; exact hw' j
        have hwi := hw' i
        rcases lt_or_gt_of_ne hi with hneg | hpos
        · have hw2 := hwin 1 (by omega) (by omega)
          have h1 := hH i (z - Pi.single i 1) e hw hw2
          have h2 := ih _ (z - Pi.single i 1)
            (hsum _ (hoff 1) (by rw [hon]; omega)) hw2
          rw [sub_add_cancel] at h1
          rw [← h1, h2]; congr 1; abel
        · have hw2 := hwin (-1) (by omega) (by omega)
          have hback : e + Pi.single i (-1) + Pi.single i 1 = e := by
            rw [add_assoc, ← Pi.single_add]; simp
          have h1 := hH i z _ hw2 (by rw [hback]; exact hw)
          have h2 := ih _ (z + Pi.single i 1)
            (hsum _ (hoff (-1)) (by rw [hon]; omega)) hw2
          rw [h2] at h1
          have h3 : (y z).1 ⟨e, hw⟩ = (y z).1 ⟨e + Pi.single i (-1) + Pi.single i 1,
            by rw [hback]; exact hw⟩ := by
              exact congrArg (y z).1 (Subtype.ext hback.symm)
          rw [h3, h1]; congr 1
          rw [add_assoc, add_comm (Pi.single i 1), hback]
    refine ⟨u, ?_, ?_⟩
    · intro z p hp hh
      exact (y z).2 p hp fun e he hw => by rw [hx _ e z rfl, hh e he]
    · funext z
      simp only [hx _ _ z rfl]

/-- The converse, so the two definitions agree. -/
theorem IsSofic.isSoficGeneral {S : Set (Config d)} (h : IsSofic S) : IsSoficGeneral S := by
  classical
  obtain ⟨B, hB, H, π, rfl⟩ := h
  let P : B × B × Fin d → Finset (Fin d → ℤ) × ((Fin d → ℤ) → B) := fun q =>
    ({0, Pi.single q.2.2 1}, fun e => if e = 0 then q.1 else q.2.1)
  have hne : ∀ i : Fin d, (Pi.single i 1 : Fin d → ℤ) ≠ 0 := fun i h => by
    have := congrFun h i; simp at this
  refine ⟨B, hB, P '' {q | ¬ H q.2.2 q.1 q.2.1}, (Set.toFinite _).image _, {0},
    fun f => π (f ⟨0, by simp⟩), ?_⟩
  ext x
  constructor
  · rintro ⟨y, hH, rfl⟩
    refine ⟨y, ?_, by simp⟩
    rintro z p ⟨⟨b, b', i⟩, hq, rfl⟩ hh
    have h1 := hh 0 (by simp [P])
    have h2 := hh (Pi.single i 1) (by simp [P])
    simp only [P, add_zero, ite_true, hne, ite_false] at h1 h2
    exact hq (h1 ▸ h2 ▸ hH i z)
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, ?_, by simp⟩
    intro i z
    by_contra hc
    refine hy z (P (y z, y (z + Pi.single i 1), i)) ⟨_, hc, rfl⟩ ?_
    intro e he
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [P, hne]

theorem isSoficGeneral_iff {S : Set (Config d)} : IsSoficGeneral S ↔ IsSofic S :=
  ⟨IsSoficGeneral.isSofic, IsSofic.isSoficGeneral⟩

end DensityShiftD
