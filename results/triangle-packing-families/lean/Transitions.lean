import Bridge

namespace TrianglePacking.Slit
noncomputable section
variable {lo hi : ℝ → ℝ} {s t u w : Point} {K : ℤ}

theorem Bridge.vertical (hs : zone lo hi s) (ht : zone lo hi t) (he : s.1 = t.1) :
    Bridge lo hi s t := by
  apply Bridge.step hs ht <;> rw [he, sub_self] <;> norm_num [unitSep]
  exact sq_nonneg _

theorem Bridge.connect {a b γ : ℝ} (hab : a ≤ b) (ha : -1 ≤ a) (hb : b ≤ 1)
    (hγ : 0 < γ) (hg : ∀ x ∈ Set.Icc a b, γ ≤ hi x - lo x)
    (hl : ∀ x y, |lo x - lo y| ≤ |x-y|) :
    Bridge lo hi (b,lo b) (a,lo a) := by
  have hs := smallStep_pos hγ
  have z (x : ℝ) (h : x ∈ Set.Icc a b) :
      zone lo hi (x,lo x) ∧ zone lo hi (x,hi x) := by
    have hx := hg x h
    have h1 := abs_le.mpr ⟨ha.trans h.1,h.2.trans hb⟩
    exact ⟨⟨h1,le_rfl,by dsimp; linarith⟩,⟨h1,by dsimp; linarith,le_rfl⟩⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(smallStep γ/2))
  rw [div_lt_iff₀ (by positivity)] at hn
  suffices ∀ x ∈ Set.Icc a b, x-a < n*(smallStep γ/2) →
      Bridge lo hi (x,lo x) (a,lo a) from this b ⟨hab,le_rfl⟩ hn
  clear hn
  induction n with
  | zero =>
    intro x hx h
    norm_num at h
    linarith [hx.1]
  | succ n ih =>
    intro x hx h
    push_cast at h
    by_cases hxa : x-a < smallStep γ
    · have h1 := (z a ⟨le_rfl,hab⟩)
      refine Bridge.trans (t := (a,hi a)) ?_ (Bridge.vertical h1.2 h1.1 rfl)
      apply Bridge.step (z x hx).1 h1.2 (sub_nonneg.mpr hx.1) (hxa.trans_le (min_le_left _ _))
      apply step_sep hxa
      have hh := hl x a
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hh
      exact le_trans (by linarith [(abs_le.mp hh).2, hg a ⟨le_rfl,hab⟩]) (le_abs_self (hi a-lo x))
    let y := x-smallStep γ/2
    have hy : y ∈ Set.Icc a b := ⟨by unfold y; linarith,by unfold y; linarith [hx.2]⟩
    have hxy : 0 ≤ x-y := by unfold y; linarith
    have he : x-y < smallStep γ := by unfold y; linarith
    refine Bridge.trans (t := (y,hi y)) ?_ ((Bridge.vertical (z y hy).2 (z y hy).1 rfl).trans
      (ih y hy (by unfold y; linarith)))
    apply Bridge.step (z x hx).1 (z y hy).2 hxy (he.trans_le (min_le_left _ _))
    apply step_sep he
    have hh := hl x y
    rw [abs_of_nonneg hxy] at hh
    exact le_trans (by linarith [(abs_le.mp hh).2, hg y hy]) (le_abs_self (hi y-lo x))

theorem Span.shift {A B d : ℤ} {f : Site → Point} (hf : Span lo hi s t K A f)
    (hl : A+d ≤ B) (hr : A-d ≤ B) : Span lo hi s t K B (fun a => f (move d a)) := by
  refine ⟨fun _ => hf.ok _, ?_, ?_, ?_⟩
  · intro a ha h
    exact hf.left (move d a) ha (by simp only [move]; omega)
  · intro a ha h
    exact hf.right (move d a) ha (by simp only [move]; omega)
  · intro a b h1 h2 hn
    exact move_sep (hf.apart _ _ h1 h2 (by simp [move]; exact fun h h' => hn (Prod.ext h h')))

/-- Keep the central boundary fixed while adding transitions on both sides. -/
theorem frame {g : Site → Point} (hl : Bridge lo hi s t) (hr : Bridge lo hi u w)
    (hc : ∀ K, 1 ≤ K → Span lo hi t u K (2*K) g) :
    ∃ L : ℤ, 1 ≤ L ∧ ∀ K, 1 ≤ K → ∃ f, Span lo hi s w K (L*K) f ∧
      ∀ a : Site, |a.1| ≤ 4*K → f a = g a := by
  obtain ⟨A,ha,hf⟩ := hl
  obtain ⟨B,hb,hh⟩ := hr
  let D := 2*(A+2)+10
  have hd : 1 ≤ D := by unfold D; omega
  refine ⟨2*(D+B)+D+8,by omega, fun K hk => ?_⟩
  obtain ⟨f,hf⟩ := hf K hk
  obtain ⟨h,hh⟩ := hh K hk
  have hp : 1 ≤ D*K := by nlinarith
  have hz := (splice hk hf (hc K hk) (by nlinarith) (by omega)).shift
    (B := D*K) (d := 6*K) (by unfold D; linarith) (by unfold D; linarith)
  have hq := (splice hk hz hh hp (by nlinarith)).shift
    (B := (2*(D+B)+D+8)*K) (d := -(D*K+4*K)) (by linarith) (by linarith)
  refine ⟨_,hq,fun a h => ?_⟩
  rw [abs_le] at h
  simp only [move, ↓reduceIte, (show a.1 + -(D*K+4*K) ≤ 0 by omega),
    neg_add_cancel_right]
  split_ifs <;> first | omega | congr 2; ring

end
end TrianglePacking.Slit
