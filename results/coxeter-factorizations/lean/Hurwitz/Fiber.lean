import Hurwitz.Fib

/-! A fibre of a homogeneous map at whose points the map is locally injective has exactly
`∏ D_j` points. -/

open MvPolynomial Filter Topology Metric

namespace Bez

variable {ι κ : Type} [Fintype ι] [Fintype κ] {G : κ → MvPolynomial ι ℂ} {D : κ → ℕ}

lemma ev_smul {p : MvPolynomial ι ℂ} {k : ℕ} (hp : p.IsHomogeneous k) (t : ℂ) (x : ι → ℂ) :
    eval (t • x) p = t ^ k * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : ∑ i ∈ s.support, s i = k := by
    have := hp (mem_support_iff.1 hs)
    have e : s.degree = k := by rw [Finsupp.degree_eq_weight_one]; exact this
    exact e
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

lemma cont : Continuous fun (x : ι → ℂ) (j : κ) => eval x (G j) :=
  continuous_pi fun j => MvPolynomial.continuous_eval _

lemma lower (hhom : ∀ j, (G j).IsHomogeneous (D j)) (hD : ∀ j, 0 < D j)
    (hz : ∀ x : ι → ℂ, (∀ j, eval x (G j) = 0) → x = 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : ι → ℂ, 1 ≤ ‖x‖ → m * ‖x‖ ≤ ‖fun j => eval x (G j)‖ := by
  have hu1 : ∀ x : ι → ℂ, 1 ≤ ‖x‖ → ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ sphere (0 : ι → ℂ) 1 := fun x hx => by
    have hn : 0 < ‖x‖ := by linarith
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ hn.ne']
  rcases (sphere (0 : ι → ℂ) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have := hu1 x hx
    rw [he] at this; exact this.elim
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : ι → ℂ) 1).exists_isMinOn hne
      (cont (G := G)).norm.continuousOn
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    refine ⟨‖fun j => eval u (G j)‖, norm_pos_iff.2 fun h => hu0 (hz u (congrFun h)),
      fun x hx => ?_⟩
    have hn : 0 < ‖x‖ := by linarith
    set w := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hw
    have hxw : x = ((‖x‖ : ℝ) : ℂ) • w := by
      rw [hw, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
    have h1 : ‖fun j => eval u (G j)‖ ≤ ‖fun j => eval w (G j)‖ := hmin (hu1 x hx)
    have h2 : ‖fun j => eval w (G j)‖ ≤ ‖fun j => eval x (G j)‖ / ‖x‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      rw [le_div_iff₀ hn]
      refine le_trans ?_ (norm_le_pi_norm (fun j => eval x (G j)) j)
      have h2 : eval x (G j) = ((‖x‖ : ℝ) : ℂ) ^ D j * eval w (G j) := by
        conv_lhs => rw [hxw]
        exact ev_smul (hhom j) _ _
      rw [h2, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
      gcongr
      exact le_self_pow₀ hx (hD j).ne'
    rw [← le_div_iff₀ hn]; exact h1.trans h2

lemma exists_near {δ : MvPolynomial κ ℂ} (hδ : δ ≠ 0) (y : κ → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y', dist y' y < ε ∧ eval y' δ ≠ 0 := by
  by_contra h
  push Not at h
  refine hδ (MvPolynomial.funext_set (fun j => ball (y j) ε) (fun j => ?_) fun x hx => ?_)
  · exact infinite_of_mem_nhds (y j) (ball_mem_nhds _ hε)
  · rw [map_zero]
    exact h x ((dist_pi_lt_iff hε).2 fun j => hx j (Set.mem_univ j))

/-- **Number of points in a fibre.** -/
theorem ncard_fiber (e : ι ≃ κ) (hhom : ∀ j, (G j).IsHomogeneous (D j)) (hD : ∀ j, 0 < D j)
    (hz : ∀ x : ι → ℂ, (∀ j, eval x (G j) = 0) → x = 0) (y : κ → ℂ)
    (hloc : ∀ x : ι → ℂ, (∀ j, eval x (G j) = y j) →
      ∃ U ∈ 𝓝 x, Set.InjOn (fun (x : ι → ℂ) j => eval x (G j)) U) :
    {x : ι → ℂ | ∀ j, eval x (G j) = y j}.Finite ∧
      {x : ι → ℂ | ∀ j, eval x (G j) = y j}.ncard = ∏ j, D j := by
  classical
  have := finite_AA hhom hD hz
  have hinj := injective_AA (G := G) e
  have : FaithfulSMul (MvPolynomial κ ℂ) (AA G) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  rw [← finrank_eq e hhom hD hz]
  set r := Module.finrank (MvPolynomial κ ℂ) (AA G) with hr
  set Φ : (ι → ℂ) → κ → ℂ := fun x j => eval x (G j) with hΦ
  have hup : ∀ s : Finset (ι → ℂ), (↑s ⊆ {x : ι → ℂ | ∀ j, eval x (G j) = y j}) → s.card ≤ r :=
    fun s hs => card_fiber_le y s fun x hx => hs hx
  have hfin : {x : ι → ℂ | ∀ j, eval x (G j) = y j}.Finite := by
    by_contra h
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq h (r + 1)
    have := hup s hs
    omega
  refine ⟨hfin, le_antisymm ?_ ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact hup _ (by rw [hfin.coe_toFinset])
  -- regular values near `y`
  obtain ⟨δ, hδ, hgen⟩ := exists_generic_points (G := G)
  have hy : ∀ m : ℕ, ∃ y', dist y' y < 1 / ((m : ℝ) + 1) ∧ eval y' δ ≠ 0 := fun m =>
    exists_near hδ y (by positivity)
  choose u hu huδ using hy
  choose x hxinj hx using fun m => hgen (u m) (huδ m)
  have hulim : Tendsto u atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hu m).le) tendsto_one_div_add_atTop_nhds_zero_nat
  -- boundedness
  obtain ⟨m₀, hm₀, hlow⟩ := lower hhom hD hz
  have hbd : ∀ m, x m ∈ closedBall (0 : Fin r → ι → ℂ) (1 + (‖y‖ + 1) / m₀) := by
    intro m
    have hpos : 0 ≤ 1 + (‖y‖ + 1) / m₀ := by positivity
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hpos]
    intro i
    by_cases h1 : 1 ≤ ‖x m i‖
    · have h2 := hlow _ h1
      have h3 : (fun j => eval (x m i) (G j)) = u m := funext (hx m i)
      rw [h3] at h2
      have h4 : ‖u m‖ ≤ ‖y‖ + 1 := by
        have h5 := (hu m).le
        have h6 : 1 / ((m : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        have h7 := norm_le_norm_add_norm_sub' (u m) y
        rw [← dist_eq_norm] at h7; linarith
      have h5 : ‖x m i‖ ≤ (‖y‖ + 1) / m₀ := by
        rw [le_div_iff₀ hm₀]; linarith
      linarith
    · have : 0 ≤ (‖y‖ + 1) / m₀ := by positivity
      linarith
  obtain ⟨z, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Fin r → ι → ℂ) _).tendsto_subseq hbd
  have hlim' : ∀ i, Tendsto (fun m => x (φ m) i) atTop (𝓝 (z i)) := fun i =>
    (tendsto_pi_nhds.1 hlim) i
  have hzfib : ∀ i j, eval (z i) (G j) = y j := by
    intro i j
    have h1 : Tendsto (fun m => Φ (x (φ m) i)) atTop (𝓝 (Φ (z i))) :=
      ((cont (G := G)).tendsto _).comp (hlim' i)
    have h2 : (fun m => Φ (x (φ m) i)) = u ∘ φ := funext fun m => funext (hx (φ m) i)
    rw [h2] at h1
    exact congrFun (tendsto_nhds_unique h1 (hulim.comp hφ.tendsto_atTop)) j
  have hzinj : Function.Injective z := by
    intro i i' h
    by_contra hne
    obtain ⟨U, hU, hUinj⟩ := hloc (z i) (hzfib i)
    have h1 := (hlim' i).eventually_mem hU
    have h2 := (hlim' i').eventually_mem (by rw [← h]; exact hU)
    obtain ⟨m, h3, h4⟩ := (h1.and h2).exists
    refine hne (hxinj (φ m) (hUinj h3 h4 ?_))
    exact funext fun j => (hx (φ m) i j).trans (hx (φ m) i' j).symm
  calc r = (Finset.univ.image z).card := by rw [Finset.card_image_of_injective _ hzinj]; simp
    _ = ((Finset.univ.image z : Finset (ι → ℂ)) : Set (ι → ℂ)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard (by
        intro p hp
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
        exact hzfib i) hfin

end Bez
