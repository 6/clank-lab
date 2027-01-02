import Flight.Ordinary

/-! # Uniform incoming caps, independent of relabeling and visit number -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : Config (Fin n)} {K v : ℝ}

def spinCoeff (d : Triple n) (K : ℝ) :=
  2*(K + 2*d.upper hm*(d.mx hm).μ*K) + 4*d.upper hm*(d.my hm).μ*K

lemma closest_caps (hα : α = 1) (d : Triple n) (hv : 1 ≤ v) (hK : 1 ≤ K)
    (hu : Singles v K q u) (hp : Pairs hm v K q u) (hc : d.Closest q)
    (hl : len v ≤ qScale n v/2) (hh : d.lower hm * len v ≤ h n v)
    (hs : d.S hm q ≤ 2*s n v) (hd : h n v ≤ d.S hm q)
    (he : ∀ i, 2*s n v ≤ Real.sqrt (m i) * (qScale n v/2))
    (hQ : d.Qge hm q (qScale n v)) :
    d.OuterBound hm u (K*v) ∧ ‖d.p hm u‖ ≤ (2*(d.my hm).μ*K)*v ∧
      (d.S hm q = h n v → ∀ i j, |d.spin hm q u i j| ≤ spinCoeff hm d K * lam n v) := by
  have hv' := zero_lt_one.trans_le hv
  obtain ⟨ho,hk,hij⟩ := ordinary_distances hm d hc hv' hl hh hs hd he hQ
  have hk' := hu d.k hk
  have hpair (h : len v ≤ ‖d.x q‖) := And.intro (hu d.i (hij h).1) (hu d.j (hij h).2)
  have hg : ‖d.g hm u‖ ≤ K*v := by
    rcases lt_or_ge ‖d.x q‖ (len v) with hr|hr
    · exact (hp _ _ d.hij (hr.trans_le (by linarith [len_pos hv']))).1
    exact center_cap _ (hpair hr).1 (hpair hr).2
  have hrel : ‖d.p hm u‖ ≤ 2*(d.my hm).μ*(K*v) := relative_cap _ hg hk'
  refine ⟨⟨center_cap _ hg hk',fun i hi => hu i (ho i hi)⟩,hrel.trans_eq (by ring),?_⟩
  intro hhit i j
  have hpx := pair_spin_control hm hα d hv hK hp hhit hpair
  have hy : ‖d.y hm q‖ ≤ d.upper hm * h n v := by
    rw [← hhit]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (d.xy_le hm q)
  have hb := mul_le_mul hy hrel (norm_nonneg _) ((norm_nonneg _).trans hy)
  change |minor (d.x q) (d.px hm u) i j + minor (d.y hm q) (d.p hm u) i j| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add (minor_bound _ _ i j)
    (minor_bound _ _ i j)).trans ?_)
  unfold spinCoeff lam at *
  linarith

theorem ordinary_caps (hα : α = 1) {A B D H : ℝ} (hp : Parameters hm A B D) (hH : 0 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ v in atTop, ∀ (q u : Config (Fin n)) (d : Triple n),
      Ordinary hm v q u → ConservedBounds m H q u → Function.Injective q →
      d.S hm q ≤ 2*s n v → d.Qge hm q (qScale n v) →
      d.OuterBound hm q (C*v) ∧ d.OuterBound hm u (C*v) ∧
      (∀ w : Triple n, d.Same w → w.Closest q → ‖w.p hm u‖ ≤ C*v) ∧
      (d.S hm q = h n v → ∀ i j, |d.spin hm q u i j| ≤ C * lam n v) := by
  obtain ⟨K,hK,hk⟩ := pair_bounds hm hα hp
  obtain ⟨L,hL,hl⟩ := position_bound hm hα hp hH
  obtain ⟨R,hR⟩ := Finite.bddAbove_range (fun d : Triple n => 2*(d.my hm).μ*K)
  obtain ⟨U,hU⟩ := Finite.bddAbove_range (fun d : Triple n => spinCoeff hm d K)
  let C := max (max K L) (max R U)
  have hkc : K ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hlc : L ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hc : ∀ᶠ v in atTop, ∀ d : Triple n, d.lower hm * len v ≤ h n v := by
    refine eventually_all.mpr fun d => ?_
    filter_upwards [h_above_binary n (d.lower hm),eventually_gt_atTop 0] with v hv hv'
    rwa [len_newton hα hv',← mul_div_assoc,mul_one]
  have hlt : (-2:ℝ) < -gamma n := by unfold gamma; split <;> norm_num
  refine ⟨C,hK.trans hkc,?_⟩
  filter_upwards [ordinary_guard hm hα hp,eventual_separation hm,hc,eventually_ge_atTop 1,
    eventually_ge_atTop H,eventually_power hlt 2] with v hg he hc hv hvH hl' q u d ho hcons hf hs hQ
  have hv' := zero_lt_one.trans_le hv
  have hg' := hg _ _ ho (hcons.energy.trans' (le_abs_self _ ) |>.trans
    (hvH.trans ((show v ≤ v^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg _) hp.energy)))) hf
  obtain ⟨hu,hp'⟩ := hk v hv _ _ hg'
  have hx : len v ≤ qScale n v/2 := by
    rw [len,hα,div_one,qScale]
    linarith
  have hclos (w : Triple n) (hw : d.Same w) (h : w.Closest q) :=
    closest_caps hm hα w hv hK hu hp' h hx (hc w) ((hw.S_eq hm q).symm.le.trans hs)
      (ho.2 w) he (hw.separated hm hQ)
  obtain ⟨w,hw,hw'⟩ := d.closest_exists q
  obtain ⟨hwu,_,hspin⟩ := hclos w hw hw'
  have hk' := mul_le_mul_of_nonneg_right hkc hv'.le
  refine ⟨outer_of_norm hm d ((hl v hv _ _ hg' hcons).trans
    (mul_le_mul_of_nonneg_right hlc hv'.le)),⟨?_,?_⟩,?_,?_⟩
  · rw [hw.cm_eq hm]; exact hwu.1.trans hk'
  · exact fun i hi => (hwu.2 i ((hw i).mp hi)).trans hk'
  · intro r hr hh
    exact (hclos r hr hh).2.1.trans (mul_le_mul_of_nonneg_right
      ((hR (Set.mem_range_self r)).trans ((le_max_left _ _).trans (le_max_right _ _))) hv'.le)
  intro hd i j
  rw [same_spin i j d hm hw]
  exact (hspin ((hw.S_eq hm q).symm.trans hd) i j).trans (mul_le_mul_of_nonneg_right
    ((hU (Set.mem_range_self w)).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((inv_pos.mpr hv').le.trans (inverse_le_lam n hv)))

end SixSeven.Flight
