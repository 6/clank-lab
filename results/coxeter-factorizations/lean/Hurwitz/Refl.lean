import Hurwitz.Uniq

/-! Consecutive partial products of the labels agree at a point over the root between them, and
the product of all labels is the Coxeter element. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {S : Inv V}

namespace Inv

/-- Lifts of small connected pieces near `a₀` are small, also at critical values. -/
lemma small_lift (a₀ : Fin S.n → ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧
    ∀ (C : Set ℂ) (L : ℂ → V), IsPreconnected C → ContinuousOn L C →
      (∀ w ∈ C, ‖S.f (L w) - a₀‖ < δ) → ∀ w ∈ C, ∀ w' ∈ C, ‖L w - L w'‖ < ε := by
  classical
  have hW := S.fin
  -- the fibre is finite
  have hfin : (S.f ⁻¹' {a₀}).Finite := by
    rcases (S.f ⁻¹' {a₀}).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]; exact finite_empty
    · refine ((Set.finite_range fun g : S.W => (g : V ≃ₗᵢ[ℂ] V) x)).subset fun y hy => ?_
      obtain ⟨g, hg, h⟩ := S.orb x y (by rw [show S.f x = a₀ from hx, show S.f y = a₀ from hy])
      exact ⟨⟨g, hg⟩, h⟩
  -- separation of its points
  obtain ⟨η, hη, hηε, hsep⟩ : ∃ η, 0 < η ∧ 2 * η ≤ ε ∧ ∀ x ∈ S.f ⁻¹' {a₀}, ∀ y ∈ S.f ⁻¹' {a₀},
      x ≠ y → 2 * η ≤ dist x y := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ (η < ε / 2 ∧
        ∀ q ∈ (hfin.toFinset ×ˢ hfin.toFinset).filter (fun q => q.1 ≠ q.2), η < dist q.1 q.2 / 2) := by
      have h0 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < ε / 2 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hε))
      refine eventually_mem_nhdsWithin.and (h0.and ((Filter.eventually_all_finset _).2 fun q hq => ?_))
      exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
        (half_pos (dist_pos.2 (Finset.mem_filter.1 hq).2)))
    obtain ⟨η, h2, h3, h4⟩ := h1.exists
    refine ⟨η, h2, by linarith, fun x hx y hy hxy => ?_⟩
    have := h4 (x, y) (Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨hfin.mem_toFinset.2 hx, hfin.mem_toFinset.2 hy⟩, hxy⟩)
    simp only at this; linarith
  -- preimages of a small ball lie near the fibre
  set O : Set V := ⋃ x ∈ S.f ⁻¹' {a₀}, ball x η with hO
  have hOo : IsOpen O := isOpen_biUnion fun _ _ => isOpen_ball
  have hcl := S.isClosedMap _ hOo.isClosed_compl
  have ha₀ : a₀ ∉ S.f '' Oᶜ := by
    rintro ⟨x, hx, h⟩
    exact hx (mem_biUnion (show x ∈ S.f ⁻¹' {a₀} from h) (mem_ball_self hη))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl a₀ ha₀
  refine ⟨δ, hδ, fun C L hC hL hd w hw w' hw' => ?_⟩
  have hmem : ∀ w ∈ C, ∃ x ∈ S.f ⁻¹' {a₀}, L w ∈ ball x η := by
    intro w hw
    by_contra h
    refine hball (show S.f (L w) ∈ ball a₀ δ by rw [mem_ball, dist_eq_norm]; exact hd w hw)
      ⟨L w, fun hm => h ?_, rfl⟩
    obtain ⟨x, hx, h1⟩ := mem_iUnion₂.1 hm
    exact ⟨x, hx, h1⟩
  obtain ⟨x, hx, hwx⟩ := hmem w hw
  have hLC : IsPreconnected (L '' C) := hC.image _ hL
  have hsub : L '' C ⊆ ball x η := by
    refine hLC.subset_left_of_subset_union isOpen_ball
      (v := ⋃ y ∈ (S.f ⁻¹' {a₀}) \ {x}, ball y η) (isOpen_biUnion fun _ _ => isOpen_ball) ?_ ?_
      ⟨L w, ⟨w, hw, rfl⟩, hwx⟩
    · rw [Set.disjoint_left]
      intro u hu hu'
      obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 hu'
      have h1 := hsep x hx y hy.1 (Ne.symm hy.2)
      have h2 := dist_triangle_left x y u
      rw [mem_ball] at hu hy'; linarith
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨y, hy, hy'⟩ := hmem u hu
      by_cases hyx : y = x
      · subst hyx; exact Or.inl hy'
      · exact Or.inr (mem_biUnion (show y ∈ (S.f ⁻¹' {a₀}) \ {x} from ⟨hy, hyx⟩) hy')
  have h1 := hsub ⟨w, hw, rfl⟩
  have h2 := hsub ⟨w', hw', rfl⟩
  rw [mem_ball] at h1 h2
  rw [← dist_eq_norm]
  linarith [dist_triangle_right (L w) (L w') x]

section

variable {a : Fin S.n → ℂ} {e : Fin S.n → ℂ} {t : List (V ≃ₗᵢ[ℂ] V)}

/-- **The point over a root.** Two consecutive partial products agree at a point over the root
between them. -/
theorem label_fix (he : ∀ i j, i < j → (e i).re < (e j).re)
    (hr : ∀ z, ¬ S.Reg (S.pt a z) ↔ ∃ i, z = e i) {G : ℕ → V ≃ₗᵢ[ℂ] V} (hG : ∀ l, G l ∈ S.W)
    (hl : ∀ l ≤ S.n, ∀ x, Slot e l x → ∃ Y₀, ∀ Y, Y₀ < Y → S.Lab a Y x (G l)) (i : Fin S.n) :
    ∃ y, S.f y = S.pt a (e i) ∧ G i.val y = G (i.val + 1) y := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨R, hv⟩ : ∃ R, S.Valid ‖a‖ R := S.exists_radius _
  have ha : ‖a‖ ≤ ‖a‖ := le_rfl
  set Y := R + 1 with hYdef
  have hY : R < Y := by linarith
  have hR := hv.1
  have hei : ∀ i, |(e i).im| ≤ R := fun i => by
    refine (abs_im_le_norm _).trans ?_
    by_contra h
    exact (hr (e i)).2 ⟨i, rfl⟩ (hv.reg ha (not_le.1 h))
  have hclear : ∀ C : Set ℂ, (∀ i, e i ∉ C) → S.Clear a C := fun C hC z hz => by
    by_contra h
    obtain ⟨i, rfl⟩ := (hr z).1 h; exact hC i hz
  have hup : ∀ z ∈ Up e, ContinuousAt (S.Vt a Y) z ∧ S.f (S.Vt a Y z) = S.pt a z := by
    intro z hz
    obtain ⟨C, ho, hc, hC, h1, h2, h3⟩ := strip_up hei hY z hz
    obtain ⟨d1, f1⟩ := Vt_diff hv ha (Or.inl hY) ho hc (hclear C hC) h1 h2
    exact ⟨d1.continuousAt, f1.self_of_nhds⟩
  have hdn : ∀ z ∈ Dn e, ContinuousAt (S.Vt a (-Y)) z ∧ S.f (S.Vt a (-Y) z) = S.pt a z := by
    intro z hz
    obtain ⟨C, ho, hc, hC, h1, h2, h3⟩ := strip_dn hei hY z hz
    obtain ⟨d1, f1⟩ := Vt_diff hv ha (Or.inr (by linarith : -Y < -R)) ho hc (hclear C hC) h1 h2
    exact ⟨d1.continuousAt, f1.self_of_nhds⟩
  -- distance to the other roots
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ, 0 < σ ∧ ∀ j, j ≠ i → σ ≤ |(e j).re - (e i).re| := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ ∀ j, j ≠ i → η ≤ |(e j).re - (e i).re| := by
      refine (eventually_mem_nhdsWithin).and (Filter.eventually_all.2 fun j => ?_)
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => (h hj).elim
      · have : (e j).re ≠ (e i).re := by
          rcases lt_or_gt_of_ne hj with h | h
          · exact (he _ _ h).ne
          · exact (he _ _ h).ne'
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 this)))] with η h _ using le_of_lt h
    exact this.exists
  have honly : ∀ z ∈ ball (e i) σ, ∀ j, (e j).re = z.re → j = i := by
    intro z hz j hj
    by_contra h
    have h1 := hσ' j h
    rw [hj] at h1
    rw [mem_ball, dist_eq_norm] at hz
    have := (abs_re_le_norm (z - e i)).trans_lt hz
    rw [sub_re] at this; linarith
  -- the partial products beside the root
  have hslotL : ∀ x, (e i).re - σ < x → x < (e i).re → Slot e i.val x := by
    intro x h1 h2
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have h3 := he j i hj
      have := hσ' j (Fin.ne_of_lt hj)
      rw [abs_of_neg (by linarith)] at this; linarith
    · rcases (show i ≤ j from hj).eq_or_lt with h | h
      · rw [← h]; exact h2
      · linarith [he i j h]
  have hslotR : ∀ x, (e i).re < x → x < (e i).re + σ → Slot e (i.val + 1) x := by
    intro x h1 h2
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rcases (show j ≤ i from Nat.lt_succ_iff.1 hj).eq_or_lt with h | h
      · rw [h]; exact h1
      · linarith [he j i h]
    · have h3 := he i j hj
      have := hσ' j (Fin.ne_of_gt hj)
      rw [abs_of_pos (by linarith)] at this; linarith
  have hVG : ∀ l ≤ S.n, ∀ z : ℂ, Slot e l z.re → S.Vt a (-Y) z = G l (S.Vt a Y z) := by
    intro l hl' z hz
    have hx : ∀ j, e j ∉ {w : ℂ | w.re = z.re} := fun j hj => by
      rcases lt_or_ge j.val l with h | h
      · exact (hz.1 j h).ne hj
      · exact (hz.2 j h).ne' hj
    obtain ⟨Y₀, h1⟩ := hl l hl' z.re hz
    exact Vt_lab hv ha hY (hclear _ hx) (hG l)
      ((h1 (max Y Y₀ + 1) (by linarith [le_max_right Y Y₀])).at hv ha hY (hclear _ hx) (hG l)
        (by linarith [le_max_left Y Y₀]))
  -- for every `ε` a point where the two products nearly agree
  have hcont : Continuous fun z : ℂ => S.pt a z := by unfold pt; fun_prop
  have key : ∀ ε, 0 < ε → ∃ y, ‖S.f y - S.pt a (e i)‖ < ε ∧ ‖G i.val y - G (i.val + 1) y‖ < 4 * ε := by
    intro ε hε
    obtain ⟨δ, hδ, hsm⟩ := small_lift (S := S) (S.pt a (e i)) hε
    obtain ⟨τ, hτ, hτb⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (min δ ε) (lt_min hδ hε)
    set r := min σ τ with hrdef
    have hr0 : 0 < r := lt_min hσ hτ
    have hb1 : ∀ z ∈ ball (e i) r, z ∈ ball (e i) σ := fun z hz => ball_subset_ball (min_le_left _ _) hz
    have hb2 : ∀ z ∈ ball (e i) r, ‖S.pt a z - S.pt a (e i)‖ < min δ ε := fun z hz => by
      rw [← dist_eq_norm]; exact hτb (mem_ball.1 (ball_subset_ball (min_le_right _ _) hz))
    set s := r / 4 with hs
    have hs0 : 0 < s := by positivity
    have hin : ∀ u v : ℝ, |u| ≤ s → |v| ≤ s → e i + (u + v * I) ∈ ball (e i) r := by
      intro u v hu hv'
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      linarith
    have hsabs : |s| ≤ s := (abs_of_pos hs0).le
    have hsabs' : |-s| ≤ s := by rw [abs_neg]; exact hsabs
    have hupU : ∀ z ∈ ball (e i) r, (z.re ≠ (e i).re ∨ (e i).im < z.im) → z ∈ Up e := by
      intro z hz h j hj
      have := honly z (hb1 z hz) j hj
      subst this
      exact h.resolve_left fun h => h hj.symm
    have hdnD : ∀ z ∈ ball (e i) r, z.im < (e i).im → z ∈ Dn e := by
      intro z hz h j hj
      have := honly z (hb1 z hz) j hj
      subst this; exact h
    -- the four pieces
    have hcomp : ∀ (H : Set ℂ), Convex ℝ H → (∀ z ∈ ball (e i) r ∩ H, z ∈ Up e) →
        ∀ w ∈ ball (e i) r ∩ H, ∀ w' ∈ ball (e i) r ∩ H, ‖S.Vt a Y w - S.Vt a Y w'‖ < ε := by
      intro H hH hU
      refine hsm _ _ ((convex_ball _ _).inter hH).isPreconnected
        (fun z hz => (hup z (hU z hz)).1.continuousWithinAt) fun z hz => ?_
      rw [(hup z (hU z hz)).2]; exact (hb2 z hz.1).trans_le (min_le_left _ _)
    set pL := e i + ((-s : ℝ) + (s : ℝ) * I) with hpL
    set pR := e i + ((s : ℝ) + (s : ℝ) * I) with hpR
    set qL := e i + ((-s : ℝ) + (-s : ℝ) * I) with hqL
    set qR := e i + ((s : ℝ) + (-s : ℝ) * I) with hqR
    have re1 : pL.re = (e i).re - s := by simp [pL]; ring
    have re2 : pR.re = (e i).re + s := by simp [pR]
    have re3 : qL.re = (e i).re - s := by simp [qL]; ring
    have re4 : qR.re = (e i).re + s := by simp [qR]
    have im1 : pL.im = (e i).im + s := by simp [pL]
    have im2 : pR.im = (e i).im + s := by simp [pR]
    have im3 : qL.im = (e i).im - s := by simp [qL]; ring
    have im4 : qR.im = (e i).im - s := by simp [qR]; ring
    have b1 : pL ∈ ball (e i) r := hin _ _ hsabs' hsabs
    have b2 : pR ∈ ball (e i) r := hin _ _ hsabs hsabs
    have b3 : qL ∈ ball (e i) r := hin _ _ hsabs' hsabs'
    have b4 : qR ∈ ball (e i) r := hin _ _ hsabs hsabs'
    have k1 : ‖S.Vt a Y pL - S.Vt a Y pR‖ < ε :=
      hcomp {z | (e i).im < z.im} (convex_halfSpace_im_gt _) (fun z hz => hupU z hz.1 (Or.inr hz.2))
        _ ⟨b1, show (e i).im < pL.im by rw [im1]; linarith⟩ _ ⟨b2, show (e i).im < pR.im by rw [im2]; linarith⟩
    have k2 : ‖S.Vt a Y qL - S.Vt a Y pL‖ < ε :=
      hcomp {z | z.re < (e i).re} (convex_halfSpace_re_lt _)
        (fun z hz => hupU z hz.1 (Or.inl (ne_of_lt hz.2)))
        _ ⟨b3, show qL.re < (e i).re by rw [re3]; linarith⟩ _ ⟨b1, show pL.re < (e i).re by rw [re1]; linarith⟩
    have k3 : ‖S.Vt a Y pR - S.Vt a Y qR‖ < ε :=
      hcomp {z | (e i).re < z.re} (convex_halfSpace_re_gt _)
        (fun z hz => hupU z hz.1 (Or.inl (ne_of_gt hz.2)))
        _ ⟨b2, show (e i).re < pR.re by rw [re2]; linarith⟩ _ ⟨b4, show (e i).re < qR.re by rw [re4]; linarith⟩
    have k4 : ‖S.Vt a (-Y) qL - S.Vt a (-Y) qR‖ < ε := by
      refine hsm (ball (e i) r ∩ {z | z.im < (e i).im}) _
        ((convex_ball _ _).inter (convex_halfSpace_im_lt _)).isPreconnected
        (fun z hz => (hdn z (hdnD z hz.1 hz.2)).1.continuousWithinAt) (fun z hz => ?_)
        _ ⟨b3, show qL.im < (e i).im by rw [im3]; linarith⟩ _ ⟨b4, show qR.im < (e i).im by rw [im4]; linarith⟩
      rw [(hdn z (hdnD z hz.1 hz.2)).2]; exact (hb2 z hz.1).trans_le (min_le_left _ _)
    have hsσ : s < σ := by
      have : r ≤ σ := min_le_left _ _
      linarith
    have g1 := hVG i.val i.2.le qL (hslotL _ (by rw [re3]; linarith) (by rw [re3]; linarith))
    have g2 := hVG (i.val + 1) i.2 qR (hslotR _ (by rw [re4]; linarith) (by rw [re4]; linarith))
    refine ⟨S.Vt a Y qL, ?_, ?_⟩
    · rw [(hup qL (hupU _ b3 (Or.inl (by rw [re3]; linarith)))).2]
      exact (hb2 _ b3).trans_le (min_le_right _ _)
    · have k5 : ‖S.Vt a Y qR - S.Vt a Y qL‖ < 3 * ε := by
        have : S.Vt a Y qR - S.Vt a Y qL = -((S.Vt a Y qL - S.Vt a Y pL) +
          (S.Vt a Y pL - S.Vt a Y pR) + (S.Vt a Y pR - S.Vt a Y qR)) := by abel
        rw [this, norm_neg]
        have := norm_add₃_le (a := S.Vt a Y qL - S.Vt a Y pL) (b := S.Vt a Y pL - S.Vt a Y pR)
          (c := S.Vt a Y pR - S.Vt a Y qR)
        linarith
      have h1 : G i.val (S.Vt a Y qL) - G (i.val + 1) (S.Vt a Y qL) =
          (S.Vt a (-Y) qL - S.Vt a (-Y) qR) + G (i.val + 1) (S.Vt a Y qR - S.Vt a Y qL) := by
        rw [g1, g2, map_sub]; abel
      rw [h1]
      refine (norm_add_le _ _).trans_lt ?_
      rw [LinearIsometryEquiv.norm_map]; linarith
  -- a limit
  choose y hy1 hy2 using fun k : ℕ => key (1 / ((k : ℝ) + 1)) (by positivity)
  have hz : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hfy : Tendsto (fun k => S.f (y k)) atTop (𝓝 (S.pt a (e i))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hy1 k).le) hz
  obtain ⟨m, hm, hbd⟩ := S.exists_bdd
  obtain ⟨B, hB⟩ := hfy.norm.bddAbove_range
  have hyb : ∀ k, y k ∈ closedBall (0 : V) (1 + B / m) := fun k => by
    rw [mem_closedBall_zero_iff]
    refine (hbd _).trans ?_
    gcongr; exact hB ⟨k, rfl⟩
  obtain ⟨y₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : V) _).tendsto_subseq hyb
  refine ⟨y₀, ?_, ?_⟩
  · exact tendsto_nhds_unique ((S.f_cont.tendsto y₀).comp hlim) (hfy.comp hφ.tendsto_atTop)
  · have h1 : Tendsto (fun k => ‖G i.val (y (φ k)) - G (i.val + 1) (y (φ k))‖) atTop
        (𝓝 ‖G i.val y₀ - G (i.val + 1) y₀‖) :=
      ((((G i.val).continuous.tendsto y₀).comp hlim).sub
        (((G (i.val + 1)).continuous.tendsto y₀).comp hlim)).norm
    have h2 : Tendsto (fun k => 4 * (1 / (((φ k : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ((hz.comp hφ.tendsto_atTop).const_mul 4)
    have h3 := le_of_tendsto_of_tendsto' h1 h2 fun k => (hy2 (φ k)).le
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

end

end Inv

end CaseFree
