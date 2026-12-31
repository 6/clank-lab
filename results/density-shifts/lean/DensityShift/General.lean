import DensityShift.Defs

/-!
# The general definition of sofic reduces to the nearest-neighbour one
-/

namespace DensityShift

/-- The window `[-R,R]²`. -/
def window (R : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

lemma mem_window {R : ℕ} {d : ℤ × ℤ} :
    d ∈ window R ↔ (-(R : ℤ) ≤ d.1 ∧ d.1 ≤ R) ∧ (-(R : ℤ) ≤ d.2 ∧ d.2 ≤ R) := by
  simp [window]

lemma exists_window (s : Finset (ℤ × ℤ)) : ∃ R : ℕ, s ⊆ window R := by
  refine ⟨s.sup (fun d => d.1.natAbs + d.2.natAbs), fun d hd => ?_⟩
  have := Finset.le_sup (f := fun d : ℤ × ℤ => d.1.natAbs + d.2.natAbs) hd
  rw [mem_window]

  omega

theorem IsSoficGeneral.isSofic {S : Set Config} (h : IsSoficGeneral S) : IsSofic S := by
  classical
  obtain ⟨A, hA, F, hF, D, Φ, rfl⟩ := h
  obtain ⟨R, hR⟩ := exists_window (D ∪ hF.toFinset.biUnion (fun p => p.1))
  have hD : ∀ d ∈ D, d ∈ window R := fun d hd => hR (Finset.mem_union_left _ hd)
  have hFR : ∀ p ∈ F, ∀ d ∈ p.1, d ∈ window R := fun p hp d hd =>
    hR (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hF.mem_toFinset.2 hp, hd⟩))
  -- letters: patterns on the window with no forbidden pattern at the centre
  let B := {b : window R → A // ∀ p ∈ F, ¬ ∀ d, ∀ hd : d ∈ p.1, ∀ hw : d ∈ window R,
    b ⟨d, hw⟩ = p.2 d}
  let T : ℤ × ℤ → B → B → Prop := fun e b b' =>
    ∀ d, ∀ h1 : d ∈ window R, ∀ h2 : d + e ∈ window R, b.1 ⟨d + e, h2⟩ = b'.1 ⟨d, h1⟩
  refine ⟨B, inferInstance, T (1, 0), T (0, 1), fun b => Φ (fun d => b.1 ⟨d.1, hD _ d.2⟩), ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun z => ⟨fun d => y (z + d.1), fun p hp hh => hy z p hp fun d hd =>
      hh d hd (hFR p hp d hd)⟩, ?_, ?_, rfl⟩
    · intro i j d h1 h2
      change y _ = y _
      congr 1; ext <;> simp <;> ring
    · intro i j d h1 h2
      change y _ = y _
      congr 1; ext <;> simp <;> ring
  · rintro ⟨y, hH, hV, rfl⟩
    have h0 : (0 : ℤ × ℤ) ∈ window R := by rw [mem_window]; simp
    let u : ℤ × ℤ → A := fun z => (y z).1 ⟨0, h0⟩
    -- the letters are read off from the centre
    have hx : ∀ n : ℕ, ∀ a b : ℤ, ∀ i j : ℤ, a.natAbs + b.natAbs = n →
        ∀ hw : (a, b) ∈ window R, (y (i, j)).1 ⟨(a, b), hw⟩ = u (i + a, j + b) := by
      intro n
      induction n with
      | zero =>
        intro a b i j hab hw
        obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
        simp only [add_zero]; rfl
      | succ n ih =>
        intro a b i j hab hw
        have hw' := mem_window.1 hw
        simp only at hw'
        rcases lt_trichotomy a 0 with ha | ha | ha
        · have hw2 : (a + 1, b) ∈ window R := by rw [mem_window]; simp only; omega
          have := hH (i - 1) j (a, b) hw (by simpa using hw2)
          rw [show i - 1 + 1 = i by ring] at this
          rw [← this]
          have := ih (a + 1) b (i - 1) j (by omega) hw2
          rw [show i - 1 + (a + 1) = i + a by ring] at this
          rw [← this]; congr 2 <;> simp
        · subst ha
          rcases lt_trichotomy b 0 with hb | hb | hb
          · have hw2 : ((0 : ℤ), b + 1) ∈ window R := by rw [mem_window]; simp only; omega
            have := hV i (j - 1) (0, b) hw (by simpa using hw2)
            rw [show j - 1 + 1 = j by ring] at this
            rw [← this]
            have := ih 0 (b + 1) i (j - 1) (by omega) hw2
            rw [show j - 1 + (b + 1) = j + b by ring] at this
            rw [← this]; congr 2 <;> simp
          · omega
          · have hw2 : ((0 : ℤ), b - 1) ∈ window R := by rw [mem_window]; simp only; omega
            have := hV i j (0, b - 1) hw2 (by simpa using hw)
            have h3 := ih 0 (b - 1) i (j + 1) (by omega) hw2
            rw [show j + 1 + (b - 1) = j + b by ring] at h3
            rw [← h3, ← this]; congr 2 <;> simp
        · have hw2 : (a - 1, b) ∈ window R := by rw [mem_window]; simp only; omega
          have := hH i j (a - 1, b) hw2 (by simpa using hw)
          have h3 := ih (a - 1) b (i + 1) j (by omega) hw2
          rw [show i + 1 + (a - 1) = i + a by ring] at h3
          rw [← h3, ← this]; congr 2 <;> simp
    have hx' : ∀ z d, ∀ hw : d ∈ window R, (y z).1 ⟨d, hw⟩ = u (z + d) := by
      rintro ⟨i, j⟩ ⟨a, b⟩ hw; exact hx _ a b i j rfl hw
    refine ⟨u, ?_, ?_⟩
    · intro z p hp hh
      exact (y z).2 p hp fun d hd hw => by rw [hx', hh d hd]
    · funext z
      simp only [hx']

/-- The converse, so the two definitions agree. -/
theorem IsSofic.isSoficGeneral {S : Set Config} (h : IsSofic S) : IsSoficGeneral S := by
  classical
  obtain ⟨B, hB, H, V, π, rfl⟩ := h
  have := Fintype.ofFinite B
  let P : B × B × Bool → Finset (ℤ × ℤ) × (ℤ × ℤ → B) := fun q =>
    ({((0 : ℤ), (0 : ℤ)), if q.2.2 then (1, 0) else (0, 1)}, fun d => if d = 0 then q.1 else q.2.1)
  refine ⟨B, hB, P '' {q | if q.2.2 then ¬ H q.1 q.2.1 else ¬ V q.1 q.2.1},
    (Set.toFinite _).image _, {0}, fun f => π (f ⟨0, by simp⟩), ?_⟩
  ext x
  constructor
  · rintro ⟨y, hH, hV, rfl⟩
    refine ⟨y, ?_, by simp⟩
    rintro ⟨i, j⟩ p ⟨⟨b, b', s⟩, hq, rfl⟩ hh
    cases s
    · have h1 := hh (0, 0) (by simp [P])
      have h2 := hh (0, 1) (by simp [P])
      simp [P] at h1 h2 hq
      exact hq (h1 ▸ h2 ▸ hV i j)
    · have h1 := hh (0, 0) (by simp [P])
      have h2 := hh (1, 0) (by simp [P])
      simp [P] at h1 h2 hq
      exact hq (h1 ▸ h2 ▸ hH i j)
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, ?_, ?_, by simp⟩
    · intro i j
      by_contra hc
      refine hy (i, j) (P (y (i, j), y (i + 1, j), true)) ⟨_, by simpa using hc, rfl⟩ ?_
      intro d hd
      simp [P] at hd
      rcases hd with rfl | rfl <;> simp [P]
    · intro i j
      by_contra hc
      refine hy (i, j) (P (y (i, j), y (i, j + 1), false)) ⟨_, by simpa using hc, rfl⟩ ?_
      intro d hd
      simp [P] at hd
      rcases hd with rfl | rfl <;> simp [P]

theorem isSoficGeneral_iff {S : Set Config} : IsSoficGeneral S ↔ IsSofic S :=
  ⟨IsSoficGeneral.isSofic, IsSofic.isSoficGeneral⟩

end DensityShift
