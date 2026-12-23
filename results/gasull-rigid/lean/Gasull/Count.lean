import Gasull.Family
import Gasull.Expand
import Gasull.Curvature

/-! Counting: at most one repelling solution, and at most two in the main case. -/

open Set Filter Topology Real Metric intervalIntegral

namespace Gasull

/-- Growth of the difference between two members of a family. -/
noncomputable def gro (a : ℝ) (C : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (z x t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, (-a + C s/(V z s*V x s))

section
variable {a : ℝ} {M C : ℝ → ℝ} {V : ℝ → ℝ → ℝ} {z : ℝ}

theorem gro_cont (cC : Continuous C) (cV : Continuous fun q : ℝ × ℝ => V q.1 q.2)
    (pV : ∀ x t, 0 < V x t) (z : ℝ) : Continuous fun q : ℝ × ℝ => gro a C V z q.1 q.2 := by
  refine continuous_parametric_primitive_of_continuous
    (f := fun x s => -a + C s/(V z s*V x s)) ?_
  refine continuous_const.add ((cC.comp continuous_snd).div
    ((cV.comp (continuous_const.prodMk continuous_snd)).mul cV) fun q => ?_)
  exact (mul_pos (pV _ _) (pV _ _)).ne'

theorem turn_eq (cC : Continuous C) {x : ℝ} (hz : Arc a M C (V z)) (hx : Arc a M C (V x))
    (z0 : V z 0 = z) (x0 : V x 0 = x) (hc : V z (2*π) = z) :
    V x (2*π) - x = (x - z)*(exp (gro a C V z x (2*π)) - 1) := by
  have h := hz.sub cC hx (2*π) ⟨two_pi_pos'.le, le_rfl⟩
  rw [z0, x0, hc] at h
  unfold gro; linear_combination h

/-- At a closed solution next to which the displacement is nonnegative, the multiplier is one and
the second-order integral is nonpositive. -/
theorem crit (cC : Continuous C) (cV : Continuous fun q : ℝ × ℝ => V q.1 q.2)
    (pV : ∀ x t, 0 < V x t)
    (hV : ∀ᶠ x in 𝓝 z, Arc a M C (V x) ∧ V x 0 = x ∧ 0 ≤ V x (2*π) - x) (hc : V z (2*π) = z) :
    gro a C V z z (2*π) = 0 ∧
      ∫ t in (0:ℝ)..2*π, C t*exp (gro a C V z z t)/V z t^3 ≤ 0 := by
  obtain ⟨hz, z0, -⟩ := hV.self_of_nhds
  have cG := gro_cont (a := a) cC cV pV z
  have cJ : Continuous fun x => gro a C V z x (2*π) :=
    cG.comp (continuous_id.prodMk continuous_const)
  have key : ∀ᶠ x in 𝓝 z, 0 ≤ (x - z)*(exp (gro a C V z x (2*π)) - 1) := by
    filter_upwards [hV] with x hx
    rw [← turn_eq cC hz hx.1 z0 hx.2.1 hc]; exact hx.2.2
  have hr : ∀ᶠ x in 𝓝[>] z, 0 ≤ gro a C V z x (2*π) := by
    filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2
    have h3 := nonneg_of_mul_nonneg_right h1 (sub_pos.2 h2)
    exact one_le_exp_iff.1 (by linarith)
  have hl : ∀ᶠ x in 𝓝[<] z, gro a C V z x (2*π) ≤ 0 := by
    filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2
    have h2 : x < z := h2
    have h3 : exp (gro a C V z x (2*π)) - 1 ≤ 0 := by
      by_contra h
      nlinarith [mul_pos (sub_pos.2 h2) (not_le.1 h)]
    exact exp_le_one_iff.1 (by linarith)
  have h0 : gro a C V z z (2*π) = 0 := le_antisymm
    (le_of_tendsto ((cJ.tendsto z).mono_left nhdsWithin_le_nhds) hl)
    (ge_of_tendsto ((cJ.tendsto z).mono_left nhdsWithin_le_nhds) hr)
  refine ⟨h0, ?_⟩
  have cVz : Continuous (V z) := cV.comp (continuous_const.prodMk continuous_id)
  have cH : Continuous fun x => ∫ t in (0:ℝ)..2*π,
      C t*exp (gro a C V z x t)/(V z t^2*V x t) := by
    refine continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => C t*exp (gro a C V z x t)/(V z t^2*V x t)) ?_ 0 (2*π)
    refine ((cC.comp continuous_snd).mul (continuous_exp.comp cG)).div
      (((cVz.comp continuous_snd).pow 2).mul cV) fun q => ?_
    exact (mul_pos (pow_pos (pV _ _) 2) (pV _ _)).ne'
  have hH : ∀ᶠ x in 𝓝[>] z, ∫ t in (0:ℝ)..2*π,
      C t*exp (gro a C V z x t)/(V z t^2*V x t) ≤ 0 := by
    filter_upwards [hr, hV.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2 h3
    have h3 : z < x := h3
    have cVx := h2.1.cont
    have i1 : IntervalIntegrable (fun s => -a + C s/(V z s*V x s)) MeasureTheory.volume 0 (2*π) :=
      (continuous_const.add (cC.div (cVz.mul cVx)
        fun t => (mul_pos (pV _ _) (pV _ _)).ne')).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => -a + C s/(V z s*V z s)) MeasureTheory.volume 0 (2*π) :=
      (continuous_const.add (cC.div (cVz.mul cVz)
        fun t => (mul_pos (pV _ _) (pV _ _)).ne')).intervalIntegrable _ _
    have e1 : gro a C V z x (2*π) - gro a C V z z (2*π)
        = -(x - z)*∫ t in (0:ℝ)..2*π, C t*exp (gro a C V z x t)/(V z t^2*V x t) := by
      unfold gro
      rw [← integral_sub i1 i2, ← integral_const_mul]
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le two_pi_pos'.le] at ht
      have h4 := hz.sub cC h2.1 t ht
      rw [z0, h2.2.1] at h4
      have p1 := pV z t; have p2 := pV x t
      have e2 : -(x - z)*(C t*exp (∫ s in (0:ℝ)..t, (-a + C s/(V z s*V x s)))/(V z t^2*V x t))
          = -(C t*((x - z)*exp (∫ s in (0:ℝ)..t, (-a + C s/(V z s*V x s))))/(V z t^2*V x t)) := by
        ring
      rw [e2, ← h4]; field_simp; ring
    rw [h0, sub_zero] at e1
    rw [e1] at h1
    by_contra h
    nlinarith [mul_pos (sub_pos.2 h3) (not_le.1 h)]
  have := le_of_tendsto ((cH.tendsto z).mono_left nhdsWithin_le_nhds) hH
  refine le_of_eq_of_le (integral_congr fun t _ => ?_) this
  congr 1

end

/-- A continuous function cannot cross upwards at two consecutive zeros. -/
theorem no_two_up {g : ℝ → ℝ} {p q : ℝ} (hpq : p < q) (cg : Continuous g) (hp : g p = 0)
    (hq : g q = 0) (hr : ∀ z ∈ Icc p q, g z = 0 → ∀ᶠ y in 𝓝[>] z, y ∈ Icc p q → 0 < g y)
    (hl : ∀ z ∈ Icc p q, g z = 0 → ∀ᶠ y in 𝓝[<] z, y ∈ Icc p q → g y < 0) : False := by
  obtain ⟨y, h1, h2⟩ := ((hr p ⟨le_rfl, hpq.le⟩ hp).and (Ioo_mem_nhdsGT hpq)).exists
  have h1 := h1 ⟨h2.1.le, h2.2.le⟩
  obtain ⟨s, hs, hs0, hs1⟩ := first_nonpos h2.2.le cg.continuousOn h1 hq.le
  have hs' : s ∈ Icc p q := ⟨h2.1.le.trans hs.1.le, hs.2⟩
  obtain ⟨w, h3, h4⟩ := ((hl s hs' hs0).and (Ioo_mem_nhdsLT hs.1)).exists
  have := h3 ⟨h2.1.le.trans h4.1.le, h4.2.le.trans hs.2⟩
  linarith [hs1 w ⟨h4.1.le, h4.2⟩]

/-- If every periodic solution repels, there is at most one. -/
theorem unique_of_expand {a : ℝ} {M C : ℝ → ℝ} (cM : Continuous M) (cC : Continuous C)
    (pM : ∀ t, M (t + 2*π) = M t) (pC : ∀ t, C (t + 2*π) = C t)
    (hexp : ∀ u, Sol a M C u → 0 < ∫ t in (0:ℝ)..2*π, (-a + C t/u t^2))
    {u w : ℝ → ℝ} (hu : Sol a M C u) (hw : Sol a M C w) : u = w := by
  wlog hlt : u 0 < w 0 generalizing u w
  · rcases lt_trichotomy (u 0) (w 0) with h | h | h
    · exact this hu hw h
    · exact hu.eq_of_start cC hw h
    · exact (this hw hu h).symm
  exfalso
  have h2 := two_pi_pos'
  have ea : ∀ f : ℝ → ℝ, aff f (fun _ => 0) 0 = f := fun f => by funext t; simp [aff]
  obtain ⟨U, cU, pU, hU⟩ := family (a0 := a) (a1 := 0) (μ0 := 0) (m1 := 0) (m2 := 0) (X := w 0)
    cM (continuous_const (y := (0:ℝ))) cC (continuous_const (y := (0:ℝ))) (u := u)
    (by rw [ea, ea]; simpa using hu) hlt.le le_rfl (fun μ hμ t => by simp)
  let V := fun x t => U x 0 t
  have cV : Continuous fun q : ℝ × ℝ => V q.1 q.2 :=
    cU.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have pV : ∀ x t, 0 < V x t := fun x t => pU x 0 t
  have hV : ∀ x ∈ Icc (u 0) (w 0), Arc a M C (V x) ∧ V x 0 = x := fun x hx => by
    obtain ⟨h3, h4, -⟩ := hU x hx 0 ⟨le_rfl, le_rfl⟩
    rw [ea, ea] at h3
    exact ⟨by simpa using h3, h4⟩
  -- a zero of the displacement is a crossing upwards
  have up : ∀ z ∈ Icc (u 0) (w 0), V z (2*π) - z = 0 →
      ∀ᶠ y in 𝓝 z, 0 < gro a C V z y (2*π) := by
    intro z hz hc
    obtain ⟨h3, h4⟩ := hV z hz
    obtain ⟨v, hv, ev⟩ := h3.extend (by linarith) pM pC
    have h5 := hexp v hv
    have h6 : gro a C V z z (2*π) = ∫ t in (0:ℝ)..2*π, (-a + C t/v t^2) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le h2.le] at ht
      simp only [ev t ht, sq]
    have cJ : Continuous fun x => gro a C V z x (2*π) :=
      (gro_cont cC cV pV z).comp (continuous_id.prodMk continuous_const)
    exact cJ.continuousAt.eventually (lt_mem_nhds (by
      show 0 < gro a C V z z (2*π)
      rw [h6]; exact h5))
  have hends : ∀ v, Sol a M C v → v 0 ∈ Icc (u 0) (w 0) → V (v 0) (2*π) - v 0 = 0 := by
    intro v hv hx
    obtain ⟨h3, h4⟩ := hV _ hx
    have := hv.arc.sub cC h3 (2*π) ⟨h2.le, le_rfl⟩
    rw [h4, sub_self, zero_mul, hv.ends] at this
    exact this
  refine no_two_up (g := fun x => V x (2*π) - x) hlt
    ((cV.comp (continuous_id.prodMk continuous_const)).sub continuous_id)
    (hends u hu ⟨le_rfl, hlt.le⟩) (hends w hw ⟨hlt.le, le_rfl⟩) (fun z hz hc => ?_)
    fun z hz hc => ?_
  · filter_upwards [(up z hz hc).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h3 h4 hy
    rw [turn_eq cC (hV z hz).1 (hV y hy).1 (hV z hz).2 (hV y hy).2 (by linarith)]
    exact mul_pos (sub_pos.2 h4) (sub_pos.2 (one_lt_exp_iff.2 h3))
  · filter_upwards [(up z hz hc).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h3 h4 hy
    rw [turn_eq cC (hV z hz).1 (hV y hy).1 (hV z hz).2 (hV y hy).2 (by linarith)]
    exact mul_neg_of_neg_of_pos (sub_neg.2 h4) (sub_pos.2 (one_lt_exp_iff.2 h3))

theorem lin_per (a b k t : ℝ) : lin a b k (t + 2*π) = lin a b k t := by
  simp [lin, sin_add_two_pi, cos_add_two_pi]
theorem quad_per (a l t : ℝ) : quad a l (t + 2*π) = quad a l t := by
  simp [quad, sin_add_two_pi, cos_add_two_pi]

/-- In the main case three periodic solutions cannot exist. -/
theorem no_three {a b k l r : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (hb0 : 0 < b) (hk : 0 < k)
    (hl : l < 0) (hA : 0 < k*r + l) {u1 u2 u3 : ℝ → ℝ} (h1 : Sol a (lin a b k) (quad a l) u1)
    (h2 : Sol a (lin a b k) (quad a l) u2) (h3 : Sol a (lin a b k) (quad a l) u3)
    (h12 : u1 0 < u2 0) (h23 : u2 0 < u3 0) : False := by
  have hπ := two_pi_pos'
  have hH : 0 < k/b + l := by
    have e : k + b*l = (k*r + l)/r - l*r := by rw [hb]; field_simp; ring
    have : 0 < k + b*l := by
      rw [e]; have := div_pos hA hr; have := mul_pos (neg_pos.2 hl) hr; linarith
    have e2 : k/b + l = (k + b*l)/b := by field_simp
    rw [e2]; positivity
  let M0 := fun t => b*cos t + k*sin t
  let M1 := fun t => b*sin t
  let C0 := fun t => l*sin t^2 - sin t*cos t
  let C1 := fun t => -sin t^2
  have eM : ∀ μ, aff M0 M1 μ = lin μ b k := fun μ => by
    funext t; simp only [aff, M0, M1, lin]; ring
  have eC : ∀ μ, aff C0 C1 μ = quad μ l := fun μ => by
    funext t; simp only [aff, C0, C1, quad]; ring
  have ea : ∀ μ : ℝ, 0 + μ*1 = μ := fun μ => by ring
  have cC0 : Continuous C0 := by fun_prop
  have cC1 : Continuous C1 := by fun_prop
  have O1 := h1.orbit hr hb
  -- `ρ` is positive above the first solution
  have rpos : ∀ t v, u1 t ≤ v → 0 < 1*v + M1 t + C1 t/v := by
    intro t v hv
    have p1 := O1.h1 t; have p2 := O1.h2 t; have p3 := O1.upos t
    have e : 1*v + M1 t + C1 t/v = (v - r*sin t)*(v - -sin t/r)/v := by
      have := p3.trans_le hv
      simp only [M1, C1]; rw [hb]; field_simp; ring
    rw [e]
    exact div_pos (mul_pos (by linarith) (by linarith)) (p3.trans_le hv)
  have par : ∀ μ u, Sol μ (lin μ b k) (quad μ l) u → -b/k < μ := fun μ u h => by
    rw [div_lt_iff₀ hk]; exact (h.orbit hr hb).ak_bound hb0 hk hl.le
  set m := -b/k with hm
  have hma : m < a := par a u1 h1
  obtain ⟨U, cU, pU, hU⟩ := family (a0 := 0) (a1 := 1) (M0 := M0) (M1 := M1) (C0 := C0) (C1 := C1)
    (μ0 := a) (m1 := m) (m2 := a) (X := u3 0) (by fun_prop) (by fun_prop) cC0 cC1 (u := u1)
    (by rw [ea, eM, eC]; exact h1) (h12.trans h23).le hma.le
    (fun μ hμ t => mul_nonpos_of_nonpos_of_nonneg (by linarith [hμ.2]) (rpos t _ le_rfl).le)
  have hx12 : u2 0 ∈ Icc (u1 0) (u3 0) := ⟨h12.le, h23.le⟩
  have haa : a ∈ Icc m a := ⟨hma.le, le_rfl⟩
  have hU' : ∀ x ∈ Icc (u1 0) (u3 0), ∀ μ ∈ Icc m a,
      Arc μ (lin μ b k) (quad μ l) (U x μ) ∧ U x μ 0 = x := fun x hx μ hμ => by
    obtain ⟨h4, h5, -⟩ := hU x hx μ hμ
    rw [ea, eM, eC] at h4; exact ⟨h4, h5⟩
  have hends : ∀ v, Sol a (lin a b k) (quad a l) v → v 0 ∈ Icc (u1 0) (u3 0) →
      U (v 0) a (2*π) = v 0 := by
    intro v hv hx
    obtain ⟨h4, h5⟩ := hU' _ hx a haa
    have := hv.arc.sub (cont_quad a l) h4 (2*π) ⟨hπ.le, le_rfl⟩
    rw [h5, sub_self, zero_mul, hv.ends] at this
    linarith
  have mono : ∀ x ∈ Icc (u1 0) (u3 0), ∀ μ ∈ Icc m a, ∀ ν ∈ Icc m a, μ < ν →
      U x ν (2*π) < U x μ (2*π) := fun x hx μ hμ ν hν hlt =>
    Arc.mono_param cC0 cC1 (hU x hx μ hμ).1 (hU x hx ν hν).1
      (by rw [(hU x hx μ hμ).2.1, (hU x hx ν hν).2.1]) hlt fun t ht =>
        rpos t _ ((hU x hx μ hμ).2.2 t (Ioo_subset_Icc_self ht))
  -- the least parameter with a closed solution
  let g := fun q : ℝ × ℝ => U q.1 q.2 (2*π) - q.1
  have cg : Continuous g := (cU.comp (continuous_id.prodMk continuous_const)).sub continuous_fst
  let Z := (Icc (u1 0) (u3 0) ×ˢ Icc m a) ∩ g ⁻¹' {0}
  have hZ : IsCompact Z := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_singleton.preimage cg)
  have hZ2 : (u2 0, a) ∈ Z := ⟨⟨hx12, haa⟩, sub_eq_zero.2 (hends u2 h2 hx12)⟩
  obtain ⟨p, hp, hmin⟩ := hZ.exists_isMinOn ⟨_, hZ2⟩ continuous_snd.continuousOn
  obtain ⟨z, s, hz, hs, hzs, hmin⟩ : ∃ z s, z ∈ Ioo (u1 0) (u3 0) ∧ s ∈ Icc m a ∧
      U z s (2*π) = z ∧ ∀ q ∈ Z, s ≤ q.2 := by
    rcases eq_or_lt_of_le hp.1.2.2 with h4 | h4
    · exact ⟨u2 0, a, ⟨h12, h23⟩, haa, hends u2 h2 hx12, fun q hq => h4 ▸ hmin hq⟩
    · have h5 : U p.1 p.2 (2*π) = p.1 := sub_eq_zero.1 hp.2
      have h6 : ∀ v, Sol a (lin a b k) (quad a l) v → p.1 = v 0 → False := fun v hv e => by
        have h7 := mono p.1 hp.1.1 p.2 hp.1.2 a haa h4
        rw [h5, e, hends v hv (e ▸ hp.1.1)] at h7
        exact lt_irrefl _ h7
      exact ⟨p.1, p.2, ⟨lt_of_le_of_ne hp.1.1.1 fun e => h6 u1 h1 e.symm,
        lt_of_le_of_ne hp.1.1.2 (h6 u3 h3)⟩, hp.1.2, h5, fun q hq => hmin hq⟩
  have hzI := Ioo_subset_Icc_self hz
  obtain ⟨v, hv, ev⟩ := (hU' z hzI s hs).1.extend (by rw [hzs, (hU' z hzI s hs).2])
    (lin_per s b k) (quad_per s l)
  have hms : m < s := par s v hv
  -- nearby the displacement is nonnegative
  have near : ∀ᶠ x in 𝓝 z, 0 ≤ U x s (2*π) - x := by
    have h4 : 0 < g (z, m) := by
      have := mono z hzI m ⟨le_rfl, hma.le⟩ s hs hms
      rw [hzs] at this; exact sub_pos.2 this
    have h5 : ∀ᶠ x in 𝓝 z, 0 < g (x, m) :=
      (cg.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually (lt_mem_nhds h4)
    filter_upwards [h5, Ioo_mem_nhds hz.1 hz.2] with x h6 h7
    by_contra hn
    obtain ⟨ν, hν, h8⟩ := intermediate_value_Icc' hms.le
      (cg.comp (continuous_const.prodMk continuous_id) : Continuous fun ν => g (x, ν)).continuousOn
      ⟨(not_le.1 hn).le, h6.le⟩
    have h8 : g (x, ν) = 0 := h8
    have h9 : s ≤ ν := hmin (x, ν) ⟨⟨Ioo_subset_Icc_self h7, hν.1, hν.2.trans hs.2⟩, h8⟩
    have h10 : ν = s := le_antisymm hν.2 h9
    rw [h10] at h8
    exact hn (le_of_eq h8.symm)
  let V := fun x t => U x s t
  have cV : Continuous fun q : ℝ × ℝ => V q.1 q.2 :=
    cU.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  obtain ⟨c1, c2⟩ := crit (a := s) (M := lin s b k) (z := z) (cont_quad s l) cV
    (fun x t => pU x s t) (by
      filter_upwards [near, Ioo_mem_nhds hz.1 hz.2] with x h6 h7
      exact ⟨(hU' x (Ioo_subset_Icc_self h7) s hs).1, (hU' x (Ioo_subset_Icc_self h7) s hs).2, h6⟩) hzs
  -- the variation along the critical orbit
  have cq := cont_quad s l
  let j := fun t => -s + quad s l t/v t^2
  have cj : Continuous j := continuous_const.add (cq.div (hv.cont.pow 2)
    fun t => (pow_pos (hv.pos t) 2).ne')
  have pj : Function.Periodic j (2*π) := fun t => by simp only [j, quad_per, hv.per]
  have ej : ∀ t ∈ Icc 0 (2*π), gro s (quad s l) V z z t = ∫ x in (0:ℝ)..t, j x := fun t ht => by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le ht.1] at hx
    simp only [j, V, ev x ⟨hx.1, hx.2.trans ht.2⟩, sq]
  let P := fun t => exp (∫ x in (0:ℝ)..t, j x)
  have N : Neutral s b k l r v P := by
    refine ⟨hv.orbit hr hb, ⟨hb0, hk, hl, hH, ?_⟩, fun t => ?_, fun t => exp_pos _, fun t => ?_⟩
    · have := hms; rw [hm, div_lt_iff₀ hk] at this; exact this
    · refine ((cj.integral_hasStrictDerivAt 0 t).hasDerivAt.exp).congr_deriv ?_
      simp only [P, j]; ring
    · simp only [P]
      rw [← integral_add_adjacent_intervals (cj.intervalIntegrable 0 t)
        (cj.intervalIntegrable t (t + 2*π)), pj.intervalIntegral_add_eq t 0, zero_add,
        ← ej (2*π) ⟨hπ.le, le_rfl⟩, c1, add_zero]
  have h4 := N.curvature
  have h5 : ∫ t in (0:ℝ)..2*π, quad s l t*P t/v t^3
      = ∫ t in (0:ℝ)..2*π, quad s l t*exp (gro s (quad s l) V z z t)/V z t^3 := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hπ.le] at ht
    simp only [P, V, ej t ht, ev t ht]
  rw [h5] at h4
  linarith

end Gasull
