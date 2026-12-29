import Slit

/-! Lemma 4. The finite chain replaces row-zero sites. -/
namespace TrianglePacking.Slit
noncomputable section

theorem gap_min {τ P a b : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Set.Icc a b, 0 < gap τ P u) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ u ∈ Set.Icc a b, γ ≤ gap τ P u := by
  have hc : Continuous (gap τ P) :=
    (continuous_const.sub v_continuous).sub (v_continuous.comp (continuous_id.sub continuous_const))
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hc.continuousOn
  exact ⟨_, h x hx, fun _ hu => hm hu⟩

def smallStep (γ : ℝ) := min (1/4) (min (γ/2) (γ^2/8))

theorem smallStep_pos {γ : ℝ} (hg : 0 < γ) : 0 < smallStep γ := by
  unfold smallStep
  positivity

theorem step_sep {γ η e : ℝ} (hη : η < smallStep γ) (he : γ-η ≤ |e|) :
    unitSep (1-η) e := by
  simp only [smallStep, lt_min_iff] at hη
  have hh := hη.2.1
  have hx := hη.2.2
  unfold unitSep
  by_cases h : η ≤ 0
  · nlinarith [sq_nonneg e]
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ γ/2)
    (show γ/2 ≤ |e| by linarith) 2
  rw [sq_abs] at hs
  nlinarith [sq_nonneg η]

theorem v_lip_one (u w : ℝ) : |v u-v w| ≤ |u-w| := by
  refine (v_lip _ _).trans (div_le_self (abs_nonneg _) ?_)
  have := height_lb
  unfold H at this
  linarith

private def shift (η : ℝ) (j : ℕ) := -(j : ℝ)*η

private def level (τ P η : ℝ) (j : ℕ) :=
  if j%2 = 0 then v (shift η j) else P-v (shift η j-τ)

private def pt (τ P η : ℝ) (j : ℕ) : Point :=
  pos (j,0) + (shift η j,level τ P η j)

private lemma pt_x (τ P η : ℝ) (j : ℕ) : (pt τ P η j).1 = j*(1-η) := by
  simp [pt, pos, shift]
  ring

private lemma neighbor {τ P γ η : ℝ} (he : 0 ≤ η) (j : ℕ)
    (hg : γ ≤ gap τ P (shift η j)) :
    γ-η ≤ |level τ P η (j+1) - level τ P η j| := by
  have hd : shift η (j+1) = shift η j - η := by unfold shift; push_cast; ring
  have h1 := v_lip_one (shift η (j+1)-τ) (shift η j-τ)
  have h2 := v_lip_one (shift η (j+1)) (shift η j)
  rw [show shift η (j+1)-τ-(shift η j-τ) = -η by rw [hd]; ring,
    abs_neg, abs_of_nonneg he] at h1
  rw [show shift η (j+1)-shift η j = -η by rw [hd]; ring,
    abs_neg, abs_of_nonneg he] at h2
  unfold gap at hg
  unfold level
  split_ifs with h h' h'
  · omega
  · exact le_trans (by linarith [(abs_le.mp h2).2]) (neg_le_abs _)
  · exact le_trans (by linarith [(abs_le.mp h1).2]) (le_abs_self _)
  · omega

private theorem pt_sep {τ P γ η : ℝ} (he : 0 ≤ η) (he' : η < smallStep γ)
    (i j : ℕ) (h : i < j) (hg : γ ≤ gap τ P (shift η i)) :
    sep (pt τ P η i) (pt τ P η j) := by
  unfold sep
  rw [pt_x, pt_x]
  by_cases h1 : j = i+1
  · subst j
    rw [show ((↑(i+1 : ℕ) : ℝ)*(1-η)-i*(1-η)) = 1-η by push_cast; ring]
    simpa [pt, pos] using step_sep he' (neighbor he i hg)
  have hij : (i : ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
  have : η < 1/4 := lt_of_lt_of_le he' (min_le_left _ _)
  exact horizontal (by nlinarith)

private theorem replace_row {τ P η γ : ℝ} (hp : 0 < P) (ht : v τ ≤ P)
    (n : ℕ) (he : 0 < η) (he' : η < smallStep γ) (hn : (n : ℝ)*η = 1)
    (hg : ∀ u ∈ Set.Icc (-1 : ℝ) 0, γ ≤ gap τ P u) (hγ : 0 < γ) :
    SolvesAt 1 τ P := by
  classical
  let A := (Finset.range n).image (fun i : ℕ => ((i : ℤ), (0 : ℤ)))
  let B := (Finset.range (n+1)).image (pt τ P η)
  have g (j : ℕ) (hj : j ∈ Finset.range (n+1)) : γ ≤ gap τ P (shift η j) := by
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    apply hg
    unfold shift
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hlt : η < 1/4 := lt_of_lt_of_le he' (min_le_left _ _)
  have inj : Function.Injective (pt τ P η) := by
    intro i j h
    have := congrArg Prod.fst h
    rw [pt_x, pt_x] at this
    exact_mod_cast mul_right_cancel₀ (by linarith : 1-η ≠ 0) this
  refine ⟨le_rfl,hp,A,B,?_,?_,?_,?_,fun _ _ _ _ h => base_sep ht h⟩
  · intro a ha
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp ha
    simp
  · have ia : Function.Injective (fun i : ℕ => ((i : ℤ), (0 : ℤ))) := by
      intro i j h
      simpa using congrArg Prod.fst h
    simp only [A, B, Finset.card_image_of_injective _ ia,
      Finset.card_image_of_injective _ inj, Finset.card_range]
  · intro a ha b hb h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => h (congrArg _ e)) with h | h
    · exact pt_sep he.le he' i j h (g i hi)
    · exact (pt_sep he.le he' j i h (g j hj)).symm
  · intro a ha b hb
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    by_cases h : b.2 = 0
    · have hout : b.1 < 0 ∨ (n : ℤ) ≤ b.1 := by
        by_contra! hn'
        exact hb (Finset.mem_image.mpr ⟨b.1.toNat,Finset.mem_range.mpr (by omega),
          Prod.ext (by simp [Int.toNat_of_nonneg hn'.1]) h.symm⟩)
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hx : (base τ P b).1 = b.1 := by simp [base, pos, h]
      rcases hout with h | h
      · apply sep.symm
        apply horizontal
        rw [pt_x, hx]
        have : (b.1 : ℝ) ≤ -1 := by exact_mod_cast (show b.1 ≤ -1 by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      · apply horizontal
        rw [pt_x, hx]
        have : (n : ℝ) ≤ b.1 := by exact_mod_cast h
        nlinarith
    · have hh := g j hj
      unfold gap at hh
      exact outer (u := shift η j) (z := level τ P η j)
        (by unfold level; split <;> linarith)
        (by unfold level; split <;> linarith) j b h

theorem chain {τ P : ℝ} (h : ∀ u, 0 < gap τ P u) : SolvesAt 1 τ P := by
  have hh := h 0
  rw [gap, v_zero, zero_sub, v_neg] at hh
  obtain ⟨γ,hγ,hg⟩ := gap_min (a := -1) (b := 0) (by norm_num) (fun u _ => h u)
  have he := smallStep_pos hγ
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / smallStep γ)
  have hn : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hn' : (0 : ℝ) < ↑(2*N : ℕ) := by push_cast; positivity
  refine replace_row (by linarith [(v_bounds τ).1]) (by linarith)
    (2*N) (η := 1 / (↑(2*N : ℕ) : ℝ)) (by positivity) ?_ ?_ hg hγ
  · rw [div_lt_iff₀ hn']
    rw [div_lt_iff₀ he] at hN
    push_cast
    nlinarith
  · field_simp

theorem wide {τ P : ℝ} (h : 2*(1-H) < P) : Solvable τ P := by
  refine ⟨1, chain fun u => ?_⟩
  unfold gap
  linarith [(v_bounds u).2.1, (v_bounds (u-τ)).2.1]

end
end TrianglePacking.Slit
