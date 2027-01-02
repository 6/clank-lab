import Flight.Paid

/-! # First contact, two-sided bootstrap, and restart at the exit -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter MeasureTheory
open scoped ENNReal

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {M H C F R D E K L T v : ℝ} {z : FullPhase (Fin n)}
    {q u : ℝ → Config (Fin n)} {G : FullPhase (Fin n) → ℝ≥0∞}

theorem paid_completes (hα : α = 1) {A B : ℝ} (hp : Parameters hm A B K)
    (H C F R D E M T : ℝ) :
    ∀ᶠ v in atTop, FastTimes hm H D E v →
      ∀ {L z q u G}, Paid hm H C F R D K L T v z q u G →
        z ∈ Ending m M T → z ∉ BoundedEnding hm M T → z ∉ endpointException hm T →
        completes hm v C K L q u := by
  have hlt : -2 + eps n < -a n := by unfold eps a; split <;> norm_num
  have hg : 0 < gamma n := by unfold gamma; split <;> norm_num
  have hcost : ∀ᶠ v in atTop, fastCost m C E v * (2*Real.pi) < 1/2 :=
    ((fastCost_limit m C E).mul_const _).eventually_lt_const (by norm_num)
  filter_upwards [eventual_separation hm, eventually_power hlt 1, isolation_window hm hα hp,
    hcost, eventually_ge_atTop H,(tendsto_rpow_neg_atTop hg).eventually_lt_const
      (show (0:ℝ) < 1/2 by norm_num)] with v he hs hw hf hvH hq hfast L z q u G p hz hex hn
    l t d hl ht hi hd
  have hv := p.large
  have hv' := zero_lt_one.trans_le hv
  have hR := zero_lt_one.trans_le p.base
  have hC : 0 < C := by linarith only [hR,p.middle,p.upper]
  have hLam : 0 < lam n v := mul_pos hv' (Real.rpow_pos_of_pos hv' _)
  have hvs : 0 < s n v := Real.rpow_pos_of_pos hv' _
  have hh : h n v < 2*s n v := by unfold h s; unfold s at hvs; linarith only [hs,hvs]
  have ht₀ : 0 ≤ t := hl.trans hi.lt.le
  have hc (x) (hx : x ∈ Icc l t) : x ∈ Ico 0 L := ⟨hl.trans hx.1,hx.2.trans_lt ht⟩
  have hsep : d.Qge hm (q t) (4*qScale n v) := by
    by_contra h
    have hen (x) (hx : x ∈ Icc l t) : totalEnergy m (q x) (u x) ≤ B*v^2 :=
      (le_abs_self _).trans ((p.conserv x (hc x hx)).energy.trans (hvH.trans
        ((show v ≤ v^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg _) hp.energy))))
    have hwin := hw q u l t d (p.regular hl ht) hi hd hen h
    have hpay := isolation_payment hα hv' hp.speed (t := t)
      (by linarith only [hd,hl]) (G := fun x => G (q x,u x)) (by
        intro x hx
        have hx' : x ∈ Icc l t := ⟨(by linarith only [hd,hx.1]),hx.2⟩
        exact p.pay.window d _ _ (hi.ordinary x hx') (p.conserv x (hc x hx'))
          (p.reg.free x (hc x hx')) (hwin x hx))
    exact (not_lt_of_ge hpay) ((p.cost t ⟨ht₀,ht⟩).trans_le (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)))
  have hq₀ : 0 < qScale n v := Real.rpow_pos_of_pos hv' _
  have hsep' : 2*qScale n v ≤ separation d hm (q t) := by
    change qScale n v < 1/2 at hq
    have hle : 2*qScale n v ≤ 4*qScale n v := by linarith
    exact (le_separation d hm).mpr ⟨by linarith,fun i h => hle.trans (hsep.1 i h),
      fun i j hi hj hij => hle.trans (hsep.2 i j hi hj hij)⟩
  have ho := p.caps _ _ d (hi.ordinary t (right_mem_Icc.mpr hi.lt.le)) (p.conserv t ⟨ht₀,ht⟩)
    (p.reg.free t ⟨ht₀,ht⟩) (hi.hits.le.trans hh.le)
    ((le_separation d hm).mp ((show qScale n v ≤ 2*qScale n v by linarith).trans hsep')).2
  have ha : Anchor d hm v (R*v) (R*lam n v) q u t := ⟨hsep',ho.2.1,ho.2.2.2 hi.hits⟩
  have hmul : 2*R ≤ C := by linarith only [p.middle,p.base,p.upper]
  have budget {a b : ℝ} := budget_of_payments hm hv hC (le_mul_of_one_le_left hv'.le p.base)
    (show 2*(R*v) ≤ C*v by rw [← mul_assoc]; gcongr)
    (le_mul_of_one_le_left hLam.le p.base) hfast hf (d := d) (q := q) (u := u) (K := K) (a := a) (b := b)
  obtain ⟨r,hr,hcap,hsr⟩ := excursion d hm hα hv (mul_pos hR hv') (mul_pos hR hLam) he hh hz hex
    p.ending p.start p.reg hl ht hi ha
    (radius_floor d hm hv (by positivity) he p.time p.reg (by rwa [p.start]) ⟨ht₀,ht⟩)
    (fun x hx hcaps => budget hx.2.le (p.regular (hl.trans hx.1) ht) hcaps
      (p.before hl ht hi hx.1 hcaps) p.pay (p.price (hl.trans hx.1) hx.2.le ht))
    (by
      intro x hx hcaps
      have sub : Icc t x ⊆ Icc l x := Icc_subset_Icc_left hi.lt.le
      exact budget hx.1.le (p.regular ht₀ hx.2)
        ⟨fun y hy => hcaps.radius y (sub hy),fun y hy => hcaps.sep y (sub hy),
          fun y hy => hcaps.speed y (sub hy),fun y hy => hcaps.spin y (sub hy)⟩
        (fun y hy => p.from_entry hl hx.2 hi hcaps y (sub hy)) p.pay (p.price ht₀ hx.1.le hx.2))
  have hst := p.from_entry hl hr.2 hi hcap
  exact ⟨r,hr,hi.enters,hsr,⟨t,⟨hi.lt,hr.1⟩,hi.hits.le⟩,hcap.radius,hcap.sep,
    fun y hy => (hst y hy).spin,fun y hy => (hst y hy).position,
    fun y hy => (hst y hy).speed,fun y hy => (hst y hy).momentum⟩

end SixSeven.Flight
