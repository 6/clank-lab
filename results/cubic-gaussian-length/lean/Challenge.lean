import GaussianBridge

/-! The two statements use directional forms in finitely many variables.
The definitions below spell out all three centered moment equations. -/
namespace Challenge

open scoped BigOperators
open CubicGaussian

abbrev Form (n : ℕ) := MvPolynomial (Fin n) ℂ

def Slices {n : ℕ} (s : ℕ) (T : Form n) : Prop :=
  ∃ u B : Fin s → Form n, (∀ i, (u i).IsHomogeneous 1) ∧
    (∀ i, (B i).IsHomogeneous 2) ∧ T = ∑ i, u i * B i

def GaussianMoments {n k : ℕ} (w : Fin k → ℂ) (l A : Fin k → Form n)
    (C T : Form n) : Prop :=
  (∑ i, w i) = 1 ∧ (∀ i, (l i).IsHomogeneous 1) ∧
  (∀ i, (A i).IsHomogeneous 2) ∧ (∑ i, w i • l i) = 0 ∧
  (∑ i, w i • (l i ^ 2 + A i)) = C ∧
  (∑ i, w i • (l i ^ 3 + 3 * l i * A i)) = T

private theorem realizes_iff {n k : ℕ} {w : Fin k → ℂ} {l A : Fin k → Form n}
    {C T : Form n} : Realizes w l A C T ↔ GaussianMoments w l A C T := by
  constructor
  · intro h
    exact ⟨h.normalized, h.linear, h.quadratic, h.centered, h.covariance,
      by simpa only [component_third] using h.third⟩
  · rintro ⟨hn, hl, hA, hc, hC, hT⟩
    exact ⟨hn, hl, hA, hc, hC, by simpa only [component_third] using hT⟩

theorem minimumLength (n : ℕ) (C T : Form n)
    (hC : C.IsHomogeneous 2) (hT : T.IsHomogeneous 3) :
    ∃ s : ℕ, IsLeast {j | Slices j T} s ∧
      IsLeast {k | ∃ (w : Fin k → ℂ) (l A : Fin k → Form n), GaussianMoments w l A C T}
        (s + 1) := by
  have eqv (k : ℕ) : (∃ (w : Fin k → ℂ) (l A : Fin k → Form n), GaussianMoments w l A C T)
      ↔ Admits k C T := by
    simp only [Admits, realizes_iff]
  simpa only [eqv, Slices, HasSlices] using main_of_inputs n C T hC hT

theorem equalWeights {n s : ℕ} {C T : Form n} (hC : C.IsHomogeneous 2)
    (h : Slices s T) : ∃ l A : Fin (s + 1) → Form n,
    GaussianMoments (fun _ => ((s + 1 : ℕ) : ℂ)⁻¹) l A C T := by
  obtain ⟨u, B, hu, hB, rfl⟩ := h
  obtain ⟨A, hm, _⟩ := equal_weight_construction u B hu hB C hC
  exact ⟨_, A, realizes_iff.mp hm⟩

example (n : ℕ) : Slices 0 (0 : Form n) := by
  refine ⟨0, 0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_⟩
  simp

example {n : ℕ} (C T : Form n) (w : Fin 0 → ℂ) (l A : Fin 0 → Form n) :
    ¬ GaussianMoments w l A C T := by
  intro h
  simpa using h.1

end Challenge

/-- info: 'Challenge.minimumLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.minimumLength

/-- info: 'Challenge.equalWeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.equalWeights
