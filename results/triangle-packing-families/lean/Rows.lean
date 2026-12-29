import TrianglePacking.Sound
import LeastSide

namespace TrianglePacking
open Layer

/-- A non-stretchable bottom is sufficient here. Use the bundle's row count,
distance identity and row separation, with no assumption of flat columns. -/
theorem fits_join {v f : ℤ} {m k : ℕ} (hv : 0 < v) (hf : 0 ≤ f) (hk : k ≤ m)
    (l : List Pt) (hp : l.Pairwise (fun a b => 4*(v*v) ≤ d2 a b))
    (hw : ∀ a ∈ l, 0 ≤ a.2 ∧ 0 ≤ a.1 ∧ a.1 + 2*a.2 ≤ ((m : ℤ)-1)*(2*v) + 2*f)
    (hc : ∀ a ∈ l, ∀ r i : ℕ, k ≤ r →
      4*(v*v) ≤ d2 a (2*v*(i : ℤ), (r : ℤ)*v + f)) :
    Fits (l.length + (T m - ∑ r ∈ Finset.range k, (m-r))) ((m : ℝ)-1+f/v) := by
  classical
  let s := l.toFinset ∪ rows v m k f
  have cross : ∀ a ∈ l.toFinset, ∀ b ∈ rows v m k f, 4*(v*v) ≤ d2 a b := by
    intro a ha b hb
    obtain ⟨r,i,h,-,-,rfl⟩ := mem_rows.mp hb
    exact hc a (List.mem_toFinset.mp ha) r i h
  have hdis : Disjoint l.toFinset (rows v m k f) := by
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    have := cross a ha a hb
    simp only [d2, sub_self] at this
    nlinarith
  have hn : l.Nodup := by
    refine hp.imp ?_
    rintro a _ h rfl
    simp only [d2, sub_self] at h
    nlinarith
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have sep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      1 ≤ ((toPlane v a).1 - (toPlane v b).1)^2 + ((toPlane v a).2 - (toPlane v b).2)^2 := by
    intro a ha b hb h
    rw [toPlane_dist hv, le_div_iff₀ (by positivity), one_mul]
    suffices 4*(v*v) ≤ d2 a b by exact_mod_cast this
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact forall_of_pairwise l hp a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) h
    · exact cross a ha b hb
    · rw [d2_comm]; exact cross b hb a ha
    · exact rows_sep ha hb h
  refine ⟨s.image (toPlane v), ?_, ?_, ?_⟩
  · have inj : Set.InjOn (toPlane v) s := by
      intro a ha b hb he
      by_contra h
      have := sep a ha b hb h
      rw [he] at this
      norm_num at this
    rw [Finset.card_image_of_injOn inj, show s = l.toFinset ∪ rows v m k f from rfl,
      Finset.card_union_of_disjoint hdis, List.toFinset_card_of_nodup hn, card_rows hv]
    have := Finset.sum_range_add_sum_Ico (fun r => m-r) hk
    rw [sum_rows] at this
    omega
  · intro p h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    have wall : 0 ≤ a.2 ∧ 0 ≤ a.1 ∧ a.1 + 2*a.2 ≤ ((m : ℤ)-1)*(2*v) + 2*f := by
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hw a (List.mem_toFinset.mp ha)
      obtain ⟨r,i,-,hr,hi,rfl⟩ := mem_rows.mp ha
      have : (i : ℤ) + r ≤ m-1 := by omega
      refine ⟨by positivity, by positivity, ?_⟩
      simp only
      nlinarith
    obtain ⟨h1,h2,h3⟩ := wall
    have hq : (0 : ℝ) ≤ a.2 := by exact_mod_cast h1
    have hx : (0 : ℝ) ≤ a.1 := by exact_mod_cast h2
    have hw' : (a.1 : ℝ) + 2*a.2 ≤ ((m : ℝ)-1)*(2*v)+2*f := by exact_mod_cast h3
    simp only [toPlane]
    rw [mul_comm (a.2 : ℝ), mul_div_assoc]
    refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _),
      mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)⟩
    · gcongr; linarith
    · field_simp
      linarith
  · intro x hx y hy h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact sep a ha b hb (fun he => h (congrArg _ he))

theorem full_triangle (m : ℕ) : Fits (T m) ((m : ℝ) - 1) := by
  simpa using fits_join (v := 1) (f := 0) (k := 0) (m := m) (by decide) le_rfl
    (Nat.zero_le _) [] List.Pairwise.nil (by simp) (by simp)

/-- The explicit row-count hypothesis of Layer follows from the walls at
the two ends of the flat strip. -/
theorem flat_width {v f c : ℤ} {m r : ℕ} {P : Finset Pt} (hv : 0 < v)
    (hf : f ≤ v) (hr : 1 ≤ r)
    (wall : ∀ a ∈ P, 0 ≤ a.1 ∧ a.1 + 2*a.2 ≤ ((m : ℤ)-1)*(2*v)+2*f)
    (flat : ∀ i j : ℤ, 0 ≤ i → i ≤ 7 → 0 ≤ j → j < r → (c+2*v*i,j*v) ∈ P) :
    r+2 ≤ m := by
  have h1 := (wall _ (flat 0 0 le_rfl (by decide) le_rfl (by omega))).1
  have h2 := (wall _ (flat 7 (r-1) (by decide) le_rfl (by omega) (by omega))).2
  simp only [mul_zero, add_zero] at h1 h2
  by_contra h
  have : (m : ℤ) ≤ r+1 := by omega
  nlinarith

theorem stretch_le {V : ℤ} {M R : ℕ} {F c : ℤ} {P : Finset Pt}
    (h : Layer V M R F c P) (g : ℕ)
    (hg : P.card = ∑ r ∈ Finset.range R, (M-r) + g) (m : ℕ) (hm : M ≤ m) :
    L (T m + g) ≤ (m : ℝ) - 1 + F / V := by
  apply (fits_of_layer h g hg m hm).L_le
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := h.R_le; omega)
  have := h.F_nonneg
  have := h.V_pos
  exact add_nonneg (sub_nonneg.mpr h1) (by positivity)

end TrianglePacking
