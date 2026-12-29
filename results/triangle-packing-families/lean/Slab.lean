import Rotation

/-! Extend a strip by two ordinary half planes. For the finite triangle
we give the unused bottom half plane a shift of −1. -/
namespace TrianglePacking.Slit
noncomputable section

def slab (f : Site → Point) (z τ P : ℝ) (K : ℤ) (a : Site) :=
  if a.2 < -K then pos a + (0,z)
  else if K < a.2 then pos a + (τ,P)
  else pos a + f a

theorem across' {a b : Site} {s t : Point} (hr : a.2 < b.2)
    (h : v (t.1-s.1) ≤ t.2-s.2) : sep (pos a + s) (pos b + t) := by
  have hs := (sep.add _ _ s).mpr (across h hr)
  rw [add_assoc, show (t.1-s.1,t.2-s.2) + s = t by ext <;> simp] at hs
  exact hs

variable {lo hi : ℝ → ℝ} {s t : Point} {K W : ℤ} {f : Site → Point}
  {z τ P : ℝ}

theorem Span.slab_sep (hf : Span lo hi s t K W f) (_hk : 1 ≤ K)
    (hl : ∀ x, v x ≤ lo x - z) (hu : ∀ x, hi x ≤ P - v (x-τ))
    (ht : v τ ≤ P-z) (a b : Site) (hn : a ≠ b) :
    sep (slab f z τ P K a) (slab f z τ P K b) := by
  have h1 (x : Site) : v ((f x).1-0) ≤ (f x).2-z := by
    rw [sub_zero]
    linarith [hl (f x).1, (hf.ok x).2.1]
  have h2 (x : Site) : v (τ-(f x).1) ≤ P-(f x).2 := by
    rw [← neg_sub,v_neg]
    linarith [(hf.ok x).2.2.trans (hu _)]
  have h3 : v (τ-0) ≤ P-z := by simpa
  unfold slab
  split_ifs
  · exact (sep.add ..).mpr (lattice_sep hn)
  · exact across' (by omega) h3
  · exact across' (by omega) (h1 b)
  · exact (across' (a := b) (b := a) (s := (0,z)) (t := (τ,P)) (by omega) h3).symm
  · exact (sep.add ..).mpr (lattice_sep hn)
  · exact (across' (a := b) (b := a) (s := f b) (t := (τ,P)) (by omega) (h2 b)).symm
  · exact (across' (a := b) (b := a) (s := (0,z)) (t := f a) (by omega) (h1 a)).symm
  · exact across' (by omega) (h2 a)
  · exact hf.apart _ _ (by rw [strip,abs_le]; omega) (by rw [strip,abs_le]; omega) hn

/-- A patch with coordinate bounds K/10 sees only the central seam.
Outside this window either a vertical or a horizontal distance suffices. -/
theorem place {g : Site → Point} {n : ℕ} {R : ℤ}
    (p : Patch (fun a => pos a+g a) n) (hr : 1 ≤ R) (hh : p.Box R)
    (hk : 10*R ≤ K) (hz : z ≤ 0) (hp : 0 ≤ P)
    (hx : ∀ a, |(f a).1| ≤ 1) (he : ∀ a : Site, |a.1| ≤ 4*K → f a = g a) :
    ∀ x ∈ p.B, ∀ a ∉ p.A, sep x (slab f z τ P K a) := by
  intro x h a ha
  obtain ⟨h1,h2⟩ := hh.2 x h
  rw [abs_le] at h1 h2
  have hr' : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have hk' : 10*(R : ℝ) ≤ K := by exact_mod_cast hk
  unfold slab
  split_ifs with hl hu
  · have hs : (a.2 : ℝ) < -(K : ℝ) := by exact_mod_cast hl
    apply sep.symm
    apply vertical
    simp only [pos,Prod.snd_add]
    nlinarith [height_lb]
  · have hs : (K : ℝ) < a.2 := by exact_mod_cast hu
    apply vertical
    simp only [pos,Prod.snd_add]
    nlinarith [height_lb]
  by_cases hw : |a.1| ≤ 4*K
  · rw [he _ hw]
    exact p.clear _ h _ ha
  have hy : -(K : ℝ) ≤ a.2 ∧ (a.2 : ℝ) ≤ K := by
    exact_mod_cast (show -K ≤ a.2 ∧ a.2 ≤ K by omega)
  have hj : 4*(K : ℝ) < |(a.1 : ℝ)| := by exact_mod_cast lt_of_not_ge hw
  rcases lt_abs.mp hj with hj | hj
  · apply horizontal
    simp only [pos,Prod.fst_add]
    linarith [(abs_le.mp (hx a)).1]
  · apply sep.symm
    apply horizontal
    simp only [pos,Prod.fst_add]
    linarith [(abs_le.mp (hx a)).2]

end
end TrianglePacking.Slit
