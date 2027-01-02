import Flight.Completion
import Flight.Lifetime
import Flight.Visits

/-! # Reduction of the visit lemma to two phase-volume estimates

One occupation bound on all compact prefixes pays both the local tests
and the total variation. The exceptional set also excludes the departure
tail, bounded endings and terminal shrinking. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter MeasureTheory
open scoped Topology ENNReal

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {M T : ℝ}

private lemma union_limit {P Q : ℝ → Set (FullPhase (Fin n))}
    (hp : Tendsto (fun v => volume (P v)) atTop (𝓝 0))
    (hq : Tendsto (fun v => volume (Q v)) atTop (𝓝 0)) :
    Tendsto (fun v => volume (P v ∪ Q v)) atTop (𝓝 0) := by
  have hu := hp.add hq
  rw [zero_add] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => bot_le) (fun _ => measure_union_le _ _)

theorem visits_of_majorants (hα : α = 1) (hn : 3 ≤ n) (hM : 0 < M) (hT : 0 ≤ T)
    (hd : ∀ c C : ℝ, 0 < c → 0 < C → DepartureEstimate hm M T c C)
    (hg : ∀ H C D K : ℝ, 1 ≤ H → 1 ≤ C → 0 < D → 0 < K → VisitMajorant hm H C D K T) :
    VisitsEstimate hm M T := by
  obtain ⟨A,B,K,hp⟩ := parameters_exist hm
  obtain ⟨H,hH,hcons⟩ := uniform_bounds hα hm hM hT
  obtain ⟨R,hR,hcaps⟩ := ordinary_caps hm hα hp (zero_le_one.trans hH)
  obtain ⟨D,E,hD,_,hfast⟩ := fast_times hm hα H
  obtain ⟨W,_,hsel⟩ := select_steps hm hα hM hT hp
  let F := (1+T)*(2*R)
  have hF : 2*R ≤ F := le_mul_of_one_le_left (by linarith) (by linarith)
  have hF' : 1 ≤ F := by linarith
  let C := max W (16*F)
  have hFC : 16*F ≤ C := le_max_right _ _
  have hC : 1 ≤ C := by linarith
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨bad,hbad,hmom⟩ := momentum_cap hm hα hF' H hd
  obtain ⟨G,b,f,hb,hf,hpay⟩ := hg H C D K hH hC hD hp.speed
  obtain ⟨r,U,hr,hU,hocc⟩ := occupation_small hm hf (G := G) (T := T)
    (hpay.mono fun _ h => ⟨h.2.1,h.2.2.1⟩)
  let δ := fun v => r v + b v*T
  have hδ : Tendsto δ atTop (𝓝 0) := by simpa [δ] using hr.add (hb.mul_const T)
  let N := BoundedEnding hm M T ∪ endpointException hm T
  have hnull : volume N = 0 :=
    measure_union_null (boundedEnding_null hm hn hM hT) (endpoint_null hm hα T)
  refine ⟨C,δ,fun v => bad v ∪ U v ∪ N,hC',hδ,
    union_limit (union_limit hbad hU) (Q := fun _ => N) (by simp [hnull]),?_⟩
  filter_upwards [eventually_ge_atTop 1,hcaps,hfast,hsel,hmom,hpay,hocc,
    hδ.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    paid_completes hm hα hp H C F R D E M T,eventual_separation hm] with
    v hv hc ht hs hmom' hpay' ho hsmall hdone he z hz hnz
  obtain ⟨L,hL,hend,q,u,h₀,hreg⟩ := lifetime hm hM hz
  have hex : z ∉ BoundedEnding hm M T := fun h => hnz (.inr (.inl h))
  have reg (t) (ht : t ∈ Ico 0 L) : Regular m q u (Icc 0 t) :=
    hreg.mono fun _ hx => ⟨hx.1,hx.2.trans_lt ht.2⟩
  let g := fun z => G v z + ENNReal.ofReal (b v)
  have hcost (t) (ht : t ∈ Ico 0 L) : (∫⁻ x in Icc 0 t, g (q x,u x)) ≤ ENNReal.ofReal (δ v) := by
    have hle := ht.2.le.trans hL.2
    have h := ho.2 z (fun h => hnz (.inl (.inr h))) t ⟨ht.1,hle⟩ q u h₀ (reg t ht)
    unfold g δ
    rw [lintegral_add_right _ measurable_const,setLIntegral_const,Real.volume_Icc,
      sub_zero,ENNReal.ofReal_add ho.1.le (mul_nonneg hpay'.1 hT),ENNReal.ofReal_mul hpay'.1]
    exact add_le_add h (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hle) bot_le)
  have p : Paid hm H C F R D K L T v z q u g :=
    ⟨hv,hR,hF,le_rfl,hFC,hL.2,hend,h₀,hreg,
      fun t h => hcons t q u ⟨h.1,h.2.le.trans hL.2⟩ (by rw [h₀];exact hz.1) (reg t h),
      hc,hmom' z hz (fun h => hnz (.inl (.inl h))) hex,hpay'.2.2.2,
      fun t h => (hcost t h).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hsmall)⟩
  have step := hs C (le_max_left _ _) z hz hex L q u hL.2 hend h₀ hreg
    (hdone ht p hz hex (fun h => hnz (.inr (.inr h))))
  obtain ⟨k,V,t,hsched⟩ := schedule_of_steps hm hα hv hC' he hL hreg step (by
    intro b hl hlt hvisit x hx
    have hx' := Ioc_subset_Icc_self hx
    have hxL : x ∈ Ico 0 L := ⟨hl.trans hx.1.le,hx.2.trans_lt hlt⟩
    exact p.pay.work b.triple _ _ ⟨p.conserv x hxL,hreg.free x hxL,hvisit.inside x hx',
      hvisit.separated x hx',hvisit.positions x hx',hvisit.velocities x hx',hvisit.spin x hx',
      hvisit.momentum x hx'⟩) hcost
  exact ⟨k,V,t,q,u,h₀,hsched⟩

end SixSeven.Flight
