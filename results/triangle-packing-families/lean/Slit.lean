import Clearance

/-! Anchor the last middle row at r = 0. The paper's row indices are
obtained by adding K−1, a common translation by (K−1)ω. This keeps the
infinite exterior fixed when K is increased. -/
namespace TrianglePacking.Slit
noncomputable section

abbrev Site := ℤ × ℤ
abbrev Point := ℝ × ℝ

def pos (a : Site) : Point := (a.1+(a.2 : ℝ)/2, a.2*H)

def sep (a b : Point) : Prop := unitSep (b.1-a.1) (b.2-a.2)

theorem sep.symm {a b : Point} (h : sep a b) : sep b a := by
  simpa only [sep, neg_sub] using unitSep.neg h

theorem sep.ne {a b : Point} (h : sep a b) : a ≠ b := by
  rintro rfl
  norm_num [sep, unitSep] at h

theorem sep.add (a b s : Point) : sep (a+s) (b+s) ↔ sep a b := by
  simp [sep]

theorem across {u z : ℝ} (h : v u ≤ z) {a b : Site} (hr : a.2 < b.2) :
    sep (pos a) (pos b + (u,z)) := by
  have hs := (row_clear ((v_bounds u).1.trans h)).mpr h (b.1-a.1) (b.2-a.2) (by omega)
  push_cast at hs
  simp only [sep, pos, Prod.fst_add, Prod.snd_add]
  convert hs using 1 <;> ring

theorem lattice_sep {a b : Site} (hne : a ≠ b) : sep (pos a) (pos b) := by
  rcases lt_trichotomy a.2 b.2 with h | h | h
  · simpa only [show ((0,0) : Point) = 0 from rfl, add_zero] using across (u := 0) (z := 0) (by simp) h
  · have hn : b.1 - a.1 ≠ 0 := by
      intro he
      exact hne (Prod.ext (by omega) h)
    have hx : (1 : ℝ) ≤ |(b.1 : ℝ)-a.1| := by exact_mod_cast Int.one_le_abs hn
    simp only [sep, unitSep, pos, h, add_sub_add_right_eq_sub, sub_self]
    nlinarith [sq_abs ((b.1 : ℝ)-a.1)]
  · exact sep.symm (by simpa only [show ((0,0) : Point) = 0 from rfl, add_zero] using across (u := 0) (z := 0) (by simp) h)

def base (τ P : ℝ) (a : Site) := if a.2 ≤ 0 then pos a else pos a + (τ,P)

theorem base_sep {τ P : ℝ} (h : v τ ≤ P) {a b : Site} (hne : a ≠ b) :
    sep (base τ P a) (base τ P b) := by
  unfold base
  split_ifs
  · exact lattice_sep hne
  · exact across h (by omega)
  · exact (across h (by omega)).symm
  · exact (sep.add _ _ _).mpr (lattice_sep hne)

/-- The removed sites and new points are finite. All three kinds of
pairwise separation are required, including the infinite unchanged part. -/
def SolvesAt (K : ℕ) (τ P : ℝ) : Prop :=
  1 ≤ K ∧ 0 < P ∧ ∃ (A : Finset Site) (B : Finset Point),
    (∀ a ∈ A, -(K : ℤ) < a.2 ∧ a.2 ≤ 0) ∧ B.card = A.card+1 ∧
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → sep a b) ∧
    (∀ a ∈ B, ∀ b ∉ A, sep a (base τ P b)) ∧
    ∀ a ∉ A, ∀ b ∉ A, a ≠ b → sep (base τ P a) (base τ P b)

def Solvable (τ P : ℝ) := ∃ K, SolvesAt K τ P

theorem SolvesAt.mono {K K' : ℕ} {τ P : ℝ} (h : SolvesAt K τ P) (hk : K ≤ K') :
    SolvesAt K' τ P := by
  obtain ⟨h1,h2,A,B,ha,hb⟩ := h
  refine ⟨h1.trans hk,h2,A,B,?_,hb⟩
  intro a h
  have := ha a h
  omega

def gap (τ P u : ℝ) := P - v u - v (u-τ)

theorem v_neg (u : ℝ) : v (-u) = v u := by
  have hd (x : ℝ) : d (-x) ≤ d x := by
    have h : d (-x) ≤ |-x - (↑(-round x) : ℝ)| := round_le _ _
    rw [Int.cast_neg, neg_sub_neg, abs_sub_comm] at h
    exact h
  have he : d (-u) = d u := le_antisymm (hd _) (by simpa only [neg_neg] using hd (-u))
  unfold v
  rw [he]

/-- A site in the last middle row clears both outer half-planes. -/
theorem outer {τ P u z : ℝ} (hl : v u ≤ z) (hh : z ≤ P-v (u-τ)) (i : ℤ)
    (b : Site) (hb : b.2 ≠ 0) : sep (pos (i,0) + (u,z)) (base τ P b) := by
  rcases lt_or_gt_of_ne hb with h | h
  · simp only [base, h.le, ↓reduceIte]
    exact (across hl h).symm
  simp only [base, not_le.mpr h, ↓reduceIte]
  have hu : v (τ-u) ≤ P-z := by rw [← neg_sub, v_neg]; linarith
  have hs := (sep.add _ _ (u,z)).mpr (across hu (a := (i,0)) (b := b) h)
  rw [add_assoc, show (τ-u,P-z) + (u,z) = (τ,P) by ext <;> simp] at hs
  exact hs

end
end TrianglePacking.Slit
