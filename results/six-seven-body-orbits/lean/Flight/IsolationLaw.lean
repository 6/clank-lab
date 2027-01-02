import Flight.MatchSelect

/-! # Occupation majorant for loss of isolation at a triple stop -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter MeasureTheory
open scoped ENNReal
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {E K H L : ℝ}

lemma isolate_rates (hα : α = 1) (hl : Low n Setting.d) (he : 1 ≤ E)
    (hK : 1 ≤ K) (hH : 0 ≤ H) (hl' : 0 ≤ L) :
    ∃ F, SmallRate (X := FullPhase (Fin n)) F ∧
      ∀ v : ℝ, 1 ≤ v → len v ≤ h n v → E*h n v ≤ qScale n v → 5*qScale n v < 1 →
      ∀ (d : Triple n) (q u : Config (Fin n)), Safe hm 1 v q u → Function.Injective q →
        ConservedBounds m H q u → ‖q‖ ≤ K*v → Singles v K q u → Pairs hm v K q u →
        diameter q d.i d.j d.k ≤ E*h n v → separation d hm q ≤ 5*qScale n v →
        ENNReal.ofReal (L*v^3) ≤ F v (q,u) := by
  classical
  let : Fintype (Triple n) := Fintype.ofFinite _
  let I := {μ : Matching (Fin n) // μ.F.Nonempty}
  obtain ⟨Q,hQ⟩ := exists_massBound m
  have he' : 1 ≤ 2*E := by linarith
  have he₀ := zero_lt_one.trans_le he'
  obtain ⟨B,hb,hb'⟩ := wide_coverage hm hα hQ le_rfl he' hH (zero_le_one.trans hK)
  choose F hf hf' using fun d : Triple n => solo_hit d hm hK he₀ hl hH hl'
  let G := fun i : I => multi i.val hm B (2*E) L
  have hg : ∀ i : I, SmallRate (G i) :=
    fun i => small_multi i.val hm hl hα hb he₀ hl' i.property
  refine ⟨_,(small_sum hf).add (small_sum hg),?_⟩
  intro v hv hv' hr hq d q u hs hi hc hn hu hp hd hsep
  have hv₀ := zero_lt_one.trans_le hv
  have hh := h_pos n hv₀
  obtain ⟨μ,hμ,ha,hx,hy⟩ := select_anchor hm d hs
    (hv'.trans (le_mul_of_one_le_left hh.le he)) hd
  have hx' : ‖q μ.j-q μ.i‖ ≤ 2*E*h n v := by linarith [norm_nonneg (q μ.j-q μ.i)]
  have hy' : ‖q μ.k-(massesAt hm μ.i μ.j).center (q μ.i) (q μ.j)‖ ≤ 2*E*h n v :=
    (center_far _ _ _ _).trans (by linarith)
  by_cases h : μ.F.Nonempty
  · let i : I := ⟨μ,h⟩
    have ht : Seen hm 1 H K v q u :=
      ⟨hv,hs,hc.energy,hc.spin,hc.center,hc.momentum,hn⟩
    have hm' := hb' n v q u hi ht μ hμ hx' hv' hy'
    refine le_trans ?_ (le_add_self (a := ∑ i, G i v (q,u)) (b := ∑ d, F d v (q,u)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => G j v (q,u))
      (fun _ _ => zero_le) (Finset.mem_univ i))
    change _ ≤ multi μ hm B (2*E) L v (q,u)
    rw [multi,indicator_of_mem hm']
    exact le_mul_of_one_le_right zero_le (μ.one_le_gain v hv₀ _)
  let w : Triple n := ⟨μ.i,μ.j,μ.k,μ.hij,μ.hik,μ.hjk⟩
  have hal : Alone w v q := by
    intro a b ht
    rcases hμ.2 a b ht with h'|h'|h'
    · exact (h ⟨_,h'⟩).elim
    · exact (h ⟨_,h'⟩).elim
    exact h'
  have hj := anchor_short hm d w hr hq ha hd hsep hx hy
  exact (hf' w v hv q u hi hc hn hu hp hal hx' hy' hj).trans
    ((Finset.single_le_sum (f := fun j => F j v (q,u)) (fun _ _ => zero_le)
      (Finset.mem_univ w)).trans le_self_add)

theorem isolation_law (hα : α = 1) (hl : Low n Setting.d) (hH : 1 ≤ H) (hl' : 0 < L) :
    IsolationLaw hm H L := by
  obtain ⟨A,B,C,hp⟩ := parameters_exist hm
  obtain ⟨J,hJ,hj⟩ := pair_bounds hm hα hp
  obtain ⟨R,hR,hr⟩ := position_bound hm hα hp (zero_le_one.trans hH)
  obtain ⟨E,he,hE⟩ := ((eventually_ge_atTop (1:ℝ)).and (eventually_all.mpr
    (fun d : Triple n => eventually_ge_atTop (2*d.upper hm + 1)))).exists
  let K := max J R
  have hk : 1 ≤ K := hJ.trans (le_max_left _ _)
  obtain ⟨F,hf,hf'⟩ := isolate_rates hm hα hl he hk (zero_le_one.trans hH) hl'.le
  have hlt : -2+eps n < -gamma n := by unfold eps gamma;split <;> norm_num
  have hlt' : 0 < gamma n := by unfold gamma;split <;> norm_num
  have hq := (tendsto_rpow_neg_atTop hlt').const_mul (5:ℝ)
  rw [mul_zero] at hq
  refine ⟨F,hf,?_⟩
  filter_upwards [ordinary_guard hm hα hp,ordinary_safe hm hα 1,eventually_ge_atTop 1,
    eventually_ge_atTop H,h_above_binary n 1,eventually_power hlt E,
    hq.eventually_lt_const zero_lt_one] with v hg hs hv hvH hb hv' hq d q u ho hc hi hn
  have hv₀ := zero_lt_one.trans_le hv
  have hg' := hg _ _ ho ((le_abs_self _).trans (hc.energy.trans
    (hvH.trans ((show v ≤ v^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg _) hp.energy))))) hi
  obtain ⟨hs',hp'⟩ := hj v hv _ _ hg'
  have h₁ : J ≤ K := le_max_left _ _
  have h₂ := mul_le_mul_of_nonneg_right h₁ hv₀.le
  refine hf' v hv (by rwa [len_newton hα hv₀]) hv' hq d q u (hs q u ho) hi hc
    ((hr v hv q u hg' hc).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv₀.le))
    (fun i h => (hs' i h).trans h₂) ?_
    (hn.1.trans (mul_le_mul_of_nonneg_right (hE d) (h_pos n hv₀).le)) hn.2
  intro i j hij hx
  obtain ⟨hg,hb,hp⟩ := hp' i j hij hx
  exact ⟨hg.trans h₂,hb.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)),hp.trans h₁⟩

theorem visits_of_departures (hα : α = 1) (hl : Low n Setting.d) {M T : ℝ} (hM : 0 < M)
    (hT : 0 ≤ T) (hd : ∀ c C : ℝ, 0 < c → 0 < C → DepartureEstimate hm M T c C) :
    VisitsEstimate hm M T :=
  visits_of_isolation hm hα hl hM hT hd fun _ _ hH hL => isolation_law hm hα hl hH hL

end SixSeven.Flight
