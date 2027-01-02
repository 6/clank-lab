import Main.SevenHigh
import Main.SevenStops

/-! The rank-eight gap rules out both stopping events at every sufficiently
large scale. The existing confined-set null theorem handles approaches
which never trigger either event. -/

noncomputable section
namespace SixSeven.Seven
open NBody MeasureTheory Filter Set
open scoped Matrix.Norms.Elementwise Topology ENNReal

set_option synthInstance.maxSize 4096

section
variable [Setting] {m : Fin 7 → ℝ} {hm : ∀ i, 0 < m i}
    {A B C M δ c v T : ℝ} {q u : ℝ → Config (Fin 7)}

theorem no_payment (hα : α = 1) (hp : Parameters hm A B C) (s : Scale m A B C δ c v)
    (hw : ∀ i j, workFactor hm i j * (4*C/c^4) * M < v)
    (hT : T ≤ M) (hst : Stopped hm A B v T q u)
    (hg : Gap (spin m (q 0) (u 0)) 8 δ) :
    ¬ Payment hm A C v T q u := by
  have hv := s.speed
  have hc := s.radius
  have hC := hp.speed
  have gap (t) (ht : t ∈ Icc 0 T) : Gap (spin m (q t) (u t)) 8 δ := by
    rwa [conserve hst.regular ht]
  have guard := hst.guard hp hv
  rintro ⟨i,j,k,hij,hik,hjk,⟨a,ha,hb,hpay⟩ | ⟨_,hdi⟩⟩
  · have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
    have hf : 0 ≤ workFactor hm i j := by
      have := (massesAt hm i j).total_pos
      have h₂ : 0 ≤ ∑ l : Others i j, m l := Finset.sum_nonneg fun l _ => (hm l).le
      unfold workFactor
      positivity
    have hint : (∫⁻ t in Icc a T, ENNReal.ofReal (workTerm hm i j k v (q t) (u t))) ≤
        ∫⁻ _t in Icc a T, ENNReal.ofReal ((4*C/c^4)/v) := by
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal ?_
      exact s.tide hp hα (guard t (hsub ht)) (gap t (hsub ht))
        (hst.safe t (hsub ht)) hij hik hjk (hb t ht)
    rw [setLIntegral_const, Real.volume_Icc] at hint
    apply hpay.not_gt
    refine (mul_le_mul_right hint _).trans_lt ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hf, ENNReal.ofReal_lt_one]
    calc
      _ ≤ workFactor hm i j * ((4*C/c^4)/v * M) := by gcongr; linarith [ha.1]
      _ = workFactor hm i j * (4*C/c^4) * M / v := by ring
      _ < 1 := (div_lt_one hv).mpr (hw i j)
  · have ht : T ∈ Icc (0:ℝ) T := ⟨hst.length,le_rfl⟩
    exact (s.no_triple hp hα (guard T ht) (gap T ht) (hst.safe T ht) hij hik hjk).not_ge
      (hdi T ⟨sub_le_self _ (hp.duration_pos hv).le,le_rfl⟩)

theorem eventually_no_paying (hα : α = 1) (hp : Parameters hm A B C)
    (M : ℝ) {z : FullPhase (Fin 7)} (hδ : 0 < δ) (hg : Gap (spin m z.1 z.2) 8 δ) :
    ∀ᶠ v : ℝ in atTop, z ∉ Paying hm A B C M v := by
  obtain ⟨c,_,hs⟩ := scales hα hp hδ
  have hw : ∀ᶠ v : ℝ in atTop, ∀ i j, workFactor hm i j * (4*C/c^4) * M < v :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_gt_atTop _
  filter_upwards [hs,hw] with v s hw
  rintro ⟨_,T,q,u,hT,hz,hst,hpay⟩
  subst z
  exact no_payment hα hp s hw hT.2 hst hg hpay

lemma ae_outside (hp : Parameters hm A B C) :
    ∀ᵐ z : FullPhase (Fin 7), ∀ n l : ℕ, 1 ≤ (l:ℝ) →
      z ∉ residualSet hm A C (n+1) l := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun l => ?_
  by_cases hl : 1 ≤ (l:ℝ)
  · have hc := hp.speed
    have h : volume (residualSet hm A C (n+1) l) = 0 :=
      confined_null hm (by simp) (by linarith [hp.size])
        (by unfold sizeLimit; positivity) (by unfold spanLimit; positivity) hl _
    have he : ∀ᵐ z, z ∉ residualSet hm A C (n+1) l :=
      ae_iff.mpr (by simpa using h)
    exact he.mono fun _ hz _ => hz
  exact Eventually.of_forall fun _ h => (hl h).elim

/-- The exceptional null set here is explicit in the proof. Only the
countable family of confined sets and initial collisions is discarded. -/
theorem forward_of_gap_ae (hα : α = 1) (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : FullPhase (Fin 7), (∃ δ > 0, Gap (spin m z.1 z.2) 8 δ) → Forward m z := by
  obtain ⟨A,B,C,hp⟩ := parameters_exist hm
  filter_upwards [initial_injective, ae_outside hp] with z hz hout
  rintro ⟨δ,hδ,hg⟩
  by_contra h
  obtain ⟨n,hn⟩ := mem_iUnion.mp (exhaust hm (show z ∈ Failure m from ⟨hz,h⟩))
  have hv : ∀ᶠ v : ℝ in atTop, 1 ≤ v ∧ Prepared hm A B v z.1 z.2 ∧
      z ∉ Paying hm A B C (n+1) v :=
    (eventually_ge_atTop 1).and ((eventually_prepared hm hp.energy hz z.2 A).and
      (eventually_no_paying hα hp (n+1) hδ hg))
  obtain ⟨l,hl,hp',hnot⟩ := (tendsto_natCast_atTop_atTop.eventually hv).exists
  exact (pay_or_confined hp hl (by positivity) hn hp').elim hnot (hout n l hl)

theorem ten_forward (hα : α = 1) (hd : 10 ≤ Setting.d) (hd' : Setting.d ≤ 11)
    (hm : ∀ i, 0 < m i) : ∀ᵐ z : FullPhase (Fin 7), Forward m z := by
  filter_upwards [generic_ten hm hd hd', forward_of_gap_ae hα hm] with z hz h
  exact h hz.2

end

theorem ten_global {d : ℕ} (hd : 10 ≤ d) (hd' : d ≤ 11)
    (m : Fin 7 → ℝ) (hm : ∀ i, 0 < m i) : Global d m := by
  let _ : Setting := ⟨d,1,by omega,by norm_num,by norm_num⟩
  exact global_of_forward rfl (ten_forward rfl hd hd' hm)

/-- Seven positive masses in any dimension at least ten, for the Newtonian
force on full position and velocity space, in both time directions. -/
theorem seven_high {d : ℕ} (hd : 10 ≤ d) (m : Fin 7 → ℝ) (hm : ∀ i, 0 < m i) :
    Global d m := by
  by_cases h : 12 ≤ d
  · exact twelve_global h m hm
  exact ten_global hd (by omega) m hm

end SixSeven.Seven
