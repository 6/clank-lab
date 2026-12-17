import Match

namespace KPR
noncomputable section
open Filter Topology

/-- Two positive spellings of one matrix, shifted by one period on
the input side. Reverse the first and cancel the common phase. -/
def Traversals (h B y : ℝ) (χ : Phase) (z w : ℂ) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (v p : ℂ) (i : Bool), p ≠ 0 ∧
    Path h B y χ i v false (z + ↑m * h - h) p k ∧
    Path h B y χ i (v+h) false (w + ↑m * h) p k

theorem Traversals.cancel {h B y : ℝ} {χ : Phase} {z w : ℂ} {k : ℕ} {pos : Bool}
    (a : if pos then Traversals h B y χ z w k else Traversals h B y χ w z k) :
    Path h B y χ false z false w 1 (k+k) := by
  split at a
  · obtain ⟨_,_,_,_,hp,l,r⟩ := a
    exact Path.pair hp l r
  obtain ⟨_,_,_,_,hp,l,r⟩ := a
  simpa using (Path.pair hp l r).back

def WordBounds (h : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
    ∀ (pos : Bool) (χ : Phase), (∀ i b, ‖χ i b‖ = 1) →
    ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
    ∀ c C : ℝ, 0 < c → 0 < C →
    (∀ᶠ n in atTop, c * r n ≤ (cuspPoint h (j n)).im ∧ (cuspPoint h (j n)).im ≤ C * r n) →
    ∃ (w : ℕ → ℂ) (B : ℕ → ℝ) (k : ℕ → ℕ) (A : ℝ), 0 < A ∧
      (∀ n, 1 ≤ B n) ∧ Moderate B ∧ Moderate (fun n => (k n : ℝ)) ∧
      (∀ᶠ n in atTop, let z := cuspPoint h (j n)
        ‖(w n - z) / (z.im : ℂ) - ↑(if pos then r n / z.im else -(r n / z.im))‖ ≤
          A * Real.sqrt z.im ∧
        if pos then Traversals h (B n) z.im χ z (w n) (k n)
        else Traversals h (B n) z.im χ (w n) z (k n)) ∧
      (∀ E : ℕ → ℝ, Moderate E →
        Tendsto (fun n => E n * toll (cuspPoint h (j n)).im) atTop (𝓝 0))

theorem WordBounds.matched {h : ℝ} (q : WordBounds h) : Matched h := by
  obtain ⟨r,p,l,q⟩ := q
  refine ⟨r,p,l,?_⟩
  intro pos χ unit j hj c C hc hC comp
  obtain ⟨w,B,k,A,ha,one,mb,mk,act,small⟩ := q pos χ unit j hj c C hc hC comp
  refine ⟨w,B,fun n => k n + k n,A,ha,one,mb,?_,?_⟩
  · filter_upwards [act] with n hn
    exact ⟨hn.1,Traversals.cancel (pos:=pos) hn.2⟩
  intro E me
  simpa only [Nat.cast_add,mul_assoc] using small _ ((mk.add mk).mul me)

/-- The two written obligations for the direct proof. -/
structure Obligations : Prop where
  inversion : ∀ (h : ℝ) (d : Data), d.valid h → ∃ b a C P, GrowingEstimate h d b a C P
  geometry : ∀ h : ℝ, 0 < h → ∀ n : ℕ,
    0 < h * |(col h n).2| → h * |(col h n).2| < 1 → WordBounds h

theorem main_of_obligations (o : Obligations) : Claim :=
  main_of_direct ⟨o.inversion, fun h hh k p u =>
    (o.geometry h hh k p u).matched.direct hh⟩

#print axioms Traversals.cancel
#print axioms WordBounds.matched
#print axioms main_of_obligations
end
end KPR
