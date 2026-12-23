import Gasull.Count
import Gasull.Opposite

/-! At most two isolated periodic solutions of the scalar equation, for all parameters. -/

open Set Filter Topology Real Metric intervalIntegral

namespace Gasull

/-- Periodic solutions arbitrarily close to `u`. -/
def Loose (a : ℝ) (M C u : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ v, Sol a M C v ∧ v ≠ u ∧ ∀ t, |v t - u t| < ε

/-- At most two periodic solutions, or `a = 0` and none of them is isolated. -/
def Good (a : ℝ) (M C : ℝ → ℝ) : Prop :=
  {u | Sol a M C u}.encard ≤ 2 ∨ a = 0 ∧ ∀ u, Sol a M C u → Loose a M C u

theorem good_of_unique {a : ℝ} {M C : ℝ → ℝ}
    (h : ∀ u w, Sol a M C u → Sol a M C w → u = w) : Good a M C := by
  refine .inl (le_trans ?_ one_le_two)
  exact Set.encard_le_one_iff.2 fun u w hu hw => h u w hu hw

theorem good_of_three {a : ℝ} {M C : ℝ → ℝ} (cC : Continuous C)
    (h : ∀ u v w, Sol a M C u → Sol a M C v → Sol a M C w → u 0 < v 0 → v 0 < w 0 → False) :
    Good a M C := by
  left
  by_contra hn
  have hn := not_le.1 hn
  have inj : InjOn (fun u : ℝ → ℝ => u 0) {u | Sol a M C u} := fun u hu w hw e =>
    Sol.eq_of_start cC hu hw e
  obtain ⟨t, ht, hc⟩ := Set.exists_subset_encard_eq (k := 3) (s := {u | Sol a M C u})
    (Order.add_one_le_of_lt hn)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 hc
  have hx : Sol a M C x := ht (by simp)
  have hy : Sol a M C y := ht (by simp)
  have hz : Sol a M C z := ht (by simp)
  have n1 : x 0 ≠ y 0 := fun e => hxy (inj hx hy e)
  have n2 : x 0 ≠ z 0 := fun e => hxz (inj hx hz e)
  have n3 : y 0 ≠ z 0 := fun e => hyz (inj hy hz e)
  rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne n3 with h3 | h3
  · exact h x y z hx hy hz h1 h3
  · exact h x z y hx hz hy h2 h3
  · linarith
  · exact h z x y hz hx hy h2 h1
  · exact h y x z hy hx hz h1 h2
  · linarith
  · exact h y z x hy hz hx h3 h2
  · exact h z y x hz hy hx h3 h1

/-- Transport along a change of variables. -/
theorem Good.map {a a' : ℝ} {M C M' C' : ℝ → ℝ} (h : Good a' M' C') (h0 : a' = 0 → a = 0) (f g : (ℝ → ℝ) → ℝ → ℝ)
    (hf : ∀ u, Sol a M C u → Sol a' M' C' (f u)) (hg : ∀ u, Sol a' M' C' u → Sol a M C (g u))
    (gf : ∀ u, g (f u) = u) (fg : ∀ u, f (g u) = u) {c : ℝ} (hc : 0 < c)
    (hd : ∀ u v ε, (∀ t, |v t - f u t| < c*ε) → ∀ t, |g v t - u t| < ε) : Good a M C := by
  rcases h with h | h
  · left
    refine le_trans ?_ h
    rw [← (Function.LeftInverse.injective gf).encard_image]
    exact Set.encard_le_encard (by rintro _ ⟨u, hu, rfl⟩; exact hf u hu)
  · refine .inr ⟨h0 h.1, fun u hu ε hε => ?_⟩
    obtain ⟨v, hv, hne, hlt⟩ := h.2 (f u) (hf u hu) (c*ε) (mul_pos hc hε)
    exact ⟨g v, hg v hv, fun e => hne (by rw [← e, fg]), hd u v ε hlt⟩

theorem Sol.shift {a : ℝ} {M C u : ℝ → ℝ} (h : Sol a M C u) (θ : ℝ) :
    Sol a (fun t => M (t + θ)) (fun t => C (t + θ)) (fun t => u (t + θ)) :=
  ⟨fun t => h.pos _, fun t => (h.du (t + θ)).comp_add_const t θ, fun t => by
    show u (t + 2*π + θ) = u (t + θ)
    rw [show t + 2*π + θ = t + θ + 2*π by ring, h.per]⟩

theorem Good.of_shift {a : ℝ} {M C : ℝ → ℝ} (θ : ℝ)
    (h : Good a (fun t => M (t + θ)) (fun t => C (t + θ))) : Good a M C := by
  refine h.map (by simp) (fun u t => u (t + θ)) (fun u t => u (t - θ)) (fun u hu => hu.shift θ)
    (fun u hu => ?_) (fun u => by funext t; simp) (fun u => by funext t; simp) one_pos
    fun u v ε hv t => ?_
  · simpa [← sub_eq_add_neg] using hu.shift (-θ)
  · simpa using hv (t - θ)

theorem Sol.rev {a : ℝ} {M C u : ℝ → ℝ} (h : Sol a M C u) :
    Sol (-a) (fun t => -M (-t)) (fun t => -C (-t)) (fun t => u (-t)) := by
  refine ⟨fun t => h.pos _, fun t => ?_, fun t => ?_⟩
  · refine ((h.du (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
    simp only [smul_eq_mul]; ring
  · show u (-(t + 2*π)) = u (-t)
    rw [← h.per]; congr 1; ring

theorem Good.of_rev {a : ℝ} {M C : ℝ → ℝ}
    (h : Good (-a) (fun t => -M (-t)) (fun t => -C (-t))) : Good a M C := by
  refine h.map (by simp) (fun u t => u (-t)) (fun u t => u (-t)) (fun u hu => hu.rev)
    (fun u hu => ?_) (fun u => by funext t; simp) (fun u => by funext t; simp) one_pos
    fun u v ε hv t => ?_
  · simpa using hu.rev
  · simpa using hv (-t)

theorem Sol.scale {a : ℝ} {M C u : ℝ → ℝ} (h : Sol a M C u) {c : ℝ} (hc : 0 < c) :
    Sol a (fun t => c*M t) (fun t => c^2*C t) (fun t => c*u t) := by
  refine ⟨fun t => mul_pos hc (h.pos t), fun t => ?_, fun t => by simp only [h.per]⟩
  refine ((h.du t).const_mul c).congr_deriv ?_
  have := h.pos t
  field_simp

theorem Good.of_scale {a : ℝ} {M C : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Good a (fun t => c*M t) (fun t => c^2*C t)) : Good a M C := by
  refine h.map (by simp) (fun u t => c*u t) (fun u t => c⁻¹*u t) (fun u hu => hu.scale hc)
    (fun u hu => ?_) (fun u => by funext t; field_simp) (fun u => by funext t; field_simp) hc
    fun u v ε hv t => ?_
  · have := hu.scale (inv_pos.2 hc)
    have e1 : (fun t => c⁻¹*(c*M t)) = M := by funext t; field_simp
    have e2 : (fun t => c⁻¹^2*(c^2*C t)) = C := by funext t; field_simp
    rwa [e1, e2] at this
  · have e : c⁻¹*v t - u t = (v t - c*u t)/c := by field_simp
    rw [e, abs_div, abs_of_pos hc, div_lt_iff₀ hc, mul_comm ε]
    exact hv t

/-- Reversible equations: every solution near a periodic one is periodic. -/
theorem good_of_odd {M C : ℝ → ℝ} (cM : Continuous M) (cC : Continuous C)
    (pM : ∀ t, M (t + 2*π) = M t) (pC : ∀ t, C (t + 2*π) = C t)
    (oM : ∀ t, M (-t) = -M t) (oC : ∀ t, C (-t) = -C t) : Good 0 M C := by
  refine .inr ⟨rfl, fun u hu ε hε => ?_⟩
  have h2 := two_pi_pos'
  have ea : ∀ f : ℝ → ℝ, aff f (fun _ => 0) 0 = f := fun f => by funext t; simp [aff]
  obtain ⟨U, cU, pU, hU⟩ := family (a0 := 0) (a1 := 0) (μ0 := 0) (m1 := 0) (m2 := 0) (X := u 0 + 1)
    cM (continuous_const (y := (0:ℝ))) cC (continuous_const (y := (0:ℝ))) (u := u)
    (by rw [ea, ea]; simpa using hu) (by linarith) le_rfl (fun μ hμ t => by simp)
  have hV : ∀ x ∈ Icc (u 0) (u 0 + 1), Arc 0 M C (U x 0) ∧ U x 0 0 = x := fun x hx => by
    obtain ⟨h3, h4, -⟩ := hU x hx 0 ⟨le_rfl, le_rfl⟩
    rw [ea, ea] at h3
    exact ⟨by simpa using h3, h4⟩
  have cV : Continuous fun q : ℝ × ℝ => U q.1 0 q.2 :=
    cU.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have base : ∀ t ∈ Icc 0 (2*π), U (u 0) 0 t = u t := fun t ht => by
    obtain ⟨h3, h4⟩ := hV (u 0) ⟨le_rfl, by linarith⟩
    have := hu.arc.sub cC h3 t ht
    rw [h4, sub_self, zero_mul] at this; linarith
  have near : ∀ᶠ x in 𝓝 (u 0), ∀ t ∈ Icc 0 (2*π), |U x 0 t - u t| < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have c1 : Continuous fun q : ℝ × ℝ => |U q.1 0 q.2 - u q.2| :=
      (cV.sub (hu.cont.comp continuous_snd)).abs
    exact c1.continuousAt.eventually (gt_mem_nhds (by simpa [base t ht] using hε))
  obtain ⟨x, h3, h4⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show u 0 < u 0 + 1 by linarith))).exists
  obtain ⟨hA, x0⟩ := hV x (Ioo_subset_Icc_self h4)
  -- the reflected solution coincides at `π`, hence at both ends
  have hB : Arc 0 M C (fun t => U x 0 (2*π - t)) := by
    refine ⟨fun t => hA.pos _, hA.cont.comp (continuous_const.sub continuous_id), fun t ht => ?_⟩
    have ht' : 2*π - t ∈ Icc 0 (2*π) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h5 := HasDerivWithinAt.scomp t (h := fun t : ℝ => 2*π - t) (h' := -1) (s := Icc 0 (2*π))
      (t' := Icc 0 (2*π)) (hA.du _ ht') ((hasDerivAt_id' t).const_sub (2*π)).hasDerivWithinAt
      fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
    refine h5.congr_deriv ?_
    have e1 : M (2*π - t) = -M t := by rw [← oM, ← pM (-t)]; congr 1; ring
    have e2 : C (2*π - t) = -C t := by rw [← oC, ← pC (-t)]; congr 1; ring
    rw [e1, e2, smul_eq_mul]; ring
  have h5 := hA.sub cC hB π ⟨pi_pos.le, by linarith [pi_pos]⟩
  simp only [show 2*π - π = π by ring, sub_self, sub_zero] at h5
  have h6 : U x 0 (2*π) = U x 0 0 := by
    have := (mul_eq_zero.1 h5.symm).resolve_right (exp_pos _).ne'; linarith
  obtain ⟨v, hv, ev⟩ := hA.extend h6 pM pC
  refine ⟨v, hv, fun e => ?_, fun t => ?_⟩
  · have := ev 0 ⟨le_rfl, h2.le⟩
    rw [e, x0] at this; linarith [h4.1]
  · have pu : Function.Periodic u (2*π) := hu.per
    have pv : Function.Periodic v (2*π) := hv.per
    obtain ⟨y, hy, e⟩ := (pv.sub pu).exists_mem_Ico₀ h2 t
    have e : v t - u t = v y - u y := e
    rw [e, ev y ⟨hy.1, hy.2.le⟩]
    exact h3 y ⟨hy.1, hy.2.le⟩

end Gasull
