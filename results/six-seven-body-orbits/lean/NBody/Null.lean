import NBody.Cells
import NBody.Cover
import NBody.Select
import NBody.Vanishing

/-!
# Approaches to a collision below a fixed stopping scale form a null set

The argument follows `CollisionPass` and `CollisionNull` in Tanaka, `TruthMines/FiveBody`
(MIT licence, see `LICENSE-truth-mines`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

variable [Setting]

local notation "δ" => Setting.d

variable {ι : Type} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i} {A M L v T : ℝ}

/-- Arbitrarily close approaches along motions which stay before the stop. -/
def Confined (hm : ∀ i, 0 < m i) (A M L v T : ℝ) (z : FullPhase ι) : Prop :=
  ∀ ε > (0:ℝ), ∃ (τ : ℝ) (q u : ℝ → Config ι), τ ∈ Icc 0 T ∧ (q 0,u 0) = z ∧
    Regular m q u (Icc 0 τ) ∧ (∀ t ∈ Icc 0 τ, Seen hm A M L v (q t) (u t)) ∧
    ∃ i j, i ≠ j ∧ ‖q τ j-q τ i‖ ≤ ε

/-- The sum of all weights at one scale. -/
def cells (hm : ∀ i, 0 < m i) (K v ρ D : ℝ) (z : FullPhase ι) : ℝ≥0∞ :=
  ∑ μ : Matching ι, μ.cell hm K v ρ D z

lemma measurable_cells (hm : ∀ i, 0 < m i) (K v ρ D : ℝ) : Measurable (cells hm K v ρ D) :=
  Finset.measurable_fun_sum _ fun μ _ => μ.measurable_cell hm K v ρ D

lemma gain_le_cells {K ρ D : ℝ} {μ : Matching ι} {z : FullPhase ι}
    (h : μ.chart hm z ∈ μ.region hm K v (K*ρ) (K*D)) :
    μ.gain v (μ.chart hm z).1 ≤ cells hm K v ρ D z := by
  have h₁ : μ.cell hm K v ρ D z = μ.gain v (μ.chart hm z).1 := by
    rw [Matching.cell, indicator_of_mem h]
  rw [← h₁]
  exact Finset.single_le_sum (f := fun μ : Matching ι => μ.cell hm K v ρ D z)
    (fun _ _ => bot_le) (Finset.mem_univ μ)

/-- The passage from `2r` to `r` takes time at least `c r^(1+α/2)`, spent in one region. -/
lemma Regular.pass {Q E K r : ℝ} {q u : ℝ → Config ι} (hQ : MassBound m Q) (hv : 1 ≤ v)
    (hA : 1 ≤ A) (hK : 1 ≤ K) (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, Seen hm A M L v (q t) (u t))
    (hc : ∀ (q u : Config ι), Function.Injective q →
      Seen hm A M L v q u → ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → ‖q j - q i‖ ≤ E * len v →
      (∀ b, Tight A v q i b → b = j) → (∀ b, Tight A v q j b → b = i) →
      ∃ μ : Matching ι, μ.i = i ∧ μ.j = j ∧ μ.k = k ∧
        (∀ ρ D : ℝ, ‖q j - q i‖ ≤ ρ → len v ≤ D →
          ‖q k - (massesAt hm i j).center (q i) (q j)‖ ≤ E * D →
            μ.chart hm (q,u) ∈ μ.region hm K v (K*ρ) (K*D)) ∧
        ENNReal.ofReal ‖u k - (massesAt hm i j).center (u i) (u j)‖ ≤
          ENNReal.ofReal (K*v) * μ.gain v (μ.chart hm (q,u)).1)
    (hAE : A ≤ E) (hLE : 4 * L ≤ E) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr : 0 < r) (hrA : 2*r < A * len v) (h₀ : 2*r ≤ ‖q 0 j-q 0 i‖) (ht : ‖q T j-q T i‖ ≤ r) :
    1 ≤ ENNReal.ofReal (K * Q * Q^(α/2) / r^(1+α/2)) *
      ∫⁻ t in Icc 0 T, cells hm K v (2*r) v (q t,u t) := by
  let x (t : ℝ) := q t j-q t i
  have hv0 : 0 < v := by linarith
  have hQ0 : 0 < Q := by linarith [hQ.one]
  have hcont : ContinuousOn (fun t => ‖x t‖) (Icc 0 T) :=
    ((h.position_cont j).sub (h.position_cont i)).norm
  obtain ⟨b,hb,hb',hlo⟩ := first_descent hT hcont (by linarith : r ≤ ‖x 0‖) ht
  have hsub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb.2
  obtain ⟨a,ha,ha',hhi⟩ := last_descent hb.1 (hcont.mono hsub) h₀
    (by linarith : ‖x b‖ ≤ 2*r)
  have hu' : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha.1
  have hsb : Icc a b ⊆ Icc 0 T := hu'.trans hsub
  let c := K * Q * Q^(α/2)
  have hc0 : 0 < c := by positivity
  have hcell t (hz : t ∈ Icc a b) : 1 ≤ cells hm K v (2*r) v (q t,u t) ∧
      ‖u t j - u t i‖ ≤ c * r^(-(α/2)) := by
    have hse := hs t (hsb hz)
    have hfr := h.free t (hsb hz)
    have htight : Tight A v (q t) i j := ⟨hij, (hhi t hz).trans_lt hrA⟩
    obtain ⟨g₁,g₂⟩ := htight.alone hse.safe
    obtain ⟨μ,rfl,rfl,rfl,h₁,-⟩ := hc (q t) (u t) hfr hse i j k hij hik hjk
      (htight.2.le.trans (mul_le_mul_of_nonneg_right hAE (len_pos hv0).le)) g₁ g₂
    have hreg := h₁ (2*r) v (hhi t hz) ((len_le_one hv).trans hv) (by
      refine (center_size _ _ _ _ _).trans ?_
      calc
        _ ≤ 4 * (L * v) := by linarith [hse.size]
        _ = 4 * L * v := by ring
        _ ≤ E * v := by gcongr)
    refine ⟨(μ.one_le_gain v hv0 _).trans (gain_le_cells hreg), ?_⟩
    have hp := hreg.2.2.1
    rw [μ.chart_apply] at hp
    simp only [Matching.pr, μ.comp_dist hm] at hp
    have hroot := root_pos hm μ.i μ.j
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hroot,
      Real.mul_rpow hroot.le (norm_nonneg _)] at hp
    have e₁ : ‖q t μ.j - q t μ.i‖ ^ (-(α/2)) ≤ r ^ (-(α/2)) :=
      Real.rpow_le_rpow_of_nonpos hr (hlo t (hu' hz)) (by linarith [α_pos])
    have e₂ : √(m μ.i * m μ.j / (m μ.i + m μ.j)) ^ (-(α/2)) ≤ Q^(α/2) := by
      have h' := hQ.rootInv μ.i μ.j
      rw [Real.rpow_neg hroot.le, ← Real.inv_rpow hroot.le, ← one_div]
      exact Real.rpow_le_rpow (by positivity) h' (by linarith [α_pos])
    have e₃ := hQ.rootInv μ.i μ.j
    rw [div_le_iff₀ hroot] at e₃
    calc
      ‖u t μ.j - u t μ.i‖ ≤ (Q * √(m μ.i * m μ.j / (m μ.i + m μ.j))) * ‖u t μ.j - u t μ.i‖ :=
        le_mul_of_one_le_left (norm_nonneg _) e₃
      _ = Q * (√(m μ.i * m μ.j / (m μ.i + m μ.j)) * ‖u t μ.j - u t μ.i‖) := by ring
      _ ≤ Q * (K * (Q^(α/2) * r^(-(α/2)))) := by
        refine mul_le_mul_of_nonneg_left (hp.trans ?_) hQ0.le
        gcongr
      _ = _ := by simp only [c]; ring
  have hel : r^(1+α/2) / c ≤ b-a := by
    have he : ‖x b-x a‖ ≤ (b-a)*(c * r^(-(α/2))) := by
      apply change_le_const ha.2
      intro t hz
      exact ⟨u t j-u t i,(h.moves (hsb hz) j).fun_sub (h.moves (hsb hz) i),(hcell t hz).2⟩
    have hh := norm_le_norm_sub_add (x a) (x b)
    rw [ha',hb',norm_sub_rev] at hh
    rw [div_le_iff₀ hc0, Real.rpow_add hr, Real.rpow_one]
    have hp := Real.rpow_pos_of_pos hr (α/2)
    have h₁ : r ≤ (b-a)*(c * r^(-(α/2))) := by linarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ hp.le
    have h₃ : r^(-(α/2)) * r^(α/2) = 1 := by rw [← Real.rpow_add hr]; simp
    calc
      _ ≤ _ := h₂
      _ = (b-a)*c*(r^(-(α/2)) * r^(α/2)) := by ring
      _ = _ := by rw [h₃, mul_one]
  have hp := Real.rpow_pos_of_pos hr (1+α/2)
  have hint : ENNReal.ofReal (r^(1+α/2) / c) ≤ ∫⁻ t in Icc 0 T, cells hm K v (2*r) v (q t,u t) := by
    refine le_trans (b := ∫⁻ _t in Icc a b, (1 : ENNReal)) ?_ ?_
    · rw [setLIntegral_const,one_mul,Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal hel
    · exact (setLIntegral_mono' measurableSet_Icc fun t hz => (hcell t hz).1).trans
        (lintegral_mono_set hsb)
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hint _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  change 1 = c / r^(1+α/2) * (r^(1+α/2) / c)
  field_simp

theorem confined_null (hm : ∀ i, 0 < m i) (hN : 3 ≤ Fintype.card ι) (hA : 1 ≤ A) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (hv : 1 ≤ v) (T : ℝ) : volume {z | Confined hm A M L v T z} = 0 := by
  obtain ⟨Q,hQ⟩ := exists_massBound m
  have hv0 : 0 < v := by linarith
  have hQ0 : 0 < Q := by linarith [hQ.one]
  obtain ⟨K,hK,hc⟩ := coverage (E := A + 4*L) hm hQ hA (by linarith) hM hL
  obtain ⟨C,hC,hC'⟩ := cells_integral hm hK
  have hα := α_pos
  have hα' := α_lt
  have hd : (2:ℝ) ≤ δ := by exact_mod_cast Setting.two_le
  have hK0 : 0 < K := by linarith
  let r (n : ℕ) : ℝ := 1/(n+1 : ℝ)
  have hr (n) : 0 < r n := by unfold r; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let e : ℝ := (δ:ℝ) - α*(δ-2)/2
  let c := K * Q * Q^(α/2)
  let S := ∑ μ : Matching ι, μ.outerSize v v
  have hS : 0 ≤ S := Finset.sum_nonneg fun μ _ => μ.outerSize_nonneg hv0.le hv0.le
  let G (n : ℕ) (z : FullPhase ι) : ℝ≥0∞ :=
    ENNReal.ofReal (c / r n^(1+α/2)) * cells hm K v (2*r n) v z
  have hbound (n) : ∫⁻ z, G n z ≤ ENNReal.ofReal (c * C * 2^e * S * r n ^ (e - (1+α/2))) := by
    have h2 : 0 < 2 * r n := by linarith [hr n]
    simp only [G, cells]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun μ _ => μ.measurable_cell hm K v _ _]
    refine (mul_le_mul_right (Finset.sum_le_sum fun μ _ => hC' μ v (2*r n) v hv h2 hv0) _).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun μ _ => by
      have := μ.outerSize_nonneg hv0.le hv0.le
      positivity, ← ENNReal.ofReal_mul (by have := hr n; positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum, Real.mul_rpow zero_le_two (hr n).le,
      Real.rpow_sub (hr n) e]
    change c / r n^(1+α/2) * (C * (2^e * r n^e * S)) = c * C * 2^e * S * (r n^e / r n^(1+α/2))
    ring
  have hex : 0 < e - (1+α/2) := by
    have : e - (1+α/2) = (δ-1)*(1-α/2) := by simp only [e]; ring
    rw [this]
    exact mul_pos (by linarith) (by linarith)
  have hlim : Tendsto (fun n => ENNReal.ofReal (c * C * 2^e * S * r n ^ (e - (1+α/2)))) atTop
      (𝓝 0) := by
    have h := (hr₀.rpow_const (Or.inr hex.le)).const_mul (c * C * 2^e * S)
    rw [Real.zero_rpow hex.ne', mul_zero] at h
    simpa using ENNReal.tendsto_ofReal h
  refine null_by_occupation (T := T) hm G
    (fun n => measurable_const.mul (measurable_cells hm _ _ _ _)) hlim hbound ?_
  intro z hz
  change Confined hm A M L v T z at hz
  obtain ⟨τ,q,u,hτ,rfl,hu',_⟩ := hz 1 one_pos
  have h₀ := hu'.free 0 (left_mem_Icc.mpr hτ.1)
  have he : Tendsto (fun n => 2*r n) atTop (𝓝 0) := by
    simpa using hr₀.const_mul 2
  have hs : ∀ᶠ n in atTop, ∀ i j, i ≠ j → 2*r n ≤ ‖q 0 j-q 0 i‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hh := norm_pos_iff.mpr (sub_ne_zero.mpr (h₀.ne (Ne.symm hij)))
    exact (he.eventually_lt_const hh).mono fun _ h _ => h.le
  have hl := len_pos hv0
  filter_upwards [hs,he.eventually_lt_const (show 0 < A * len v by positivity)] with n hn hn'
  obtain ⟨b,x,y,ht,heq,hreg,hg,i,j,hij,hj⟩ := hz (r n) (hr n)
  refine ⟨b,x,y,ht,heq,hreg,?_⟩
  obtain ⟨k,hk⟩ : ∃ k, k ∉ ({i,j} : Set ι) := by
    classical
    by_contra! hcon
    have h₁ : (Finset.univ : Finset ι) ⊆ {i,j} := fun k _ => by
      simpa using hcon k
    have h₂ := (Finset.card_le_card h₁).trans Finset.card_le_two
    rw [Finset.card_univ] at h₂
    omega
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hk
  have hcov := hreg.pass hQ hv hA hK ht.1 hg (hc v) (by linarith) (by linarith) hij
    (Ne.symm hk.1) (Ne.symm hk.2) (hr n) hn' (by rw [(Prod.mk.inj heq).1]; exact hn i j hij) hj
  simp only [G]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact hcov

end NBody
