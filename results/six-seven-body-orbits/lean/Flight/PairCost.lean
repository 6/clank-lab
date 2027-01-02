import Flight.FractionCost

/-! # Momentum payment for an ordinary edge and a target edge, or two
edges aimed at one target -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory
open scoped ENNReal
set_option synthInstance.maxSize 3072
variable [Setting] {ι : Type} [Fintype ι] [DecidableEq ι] {i j s : ι}
    {m : ι → ℝ} {k : ℕ} {B W L U V P R S θ : ℝ}
local notation "d" => Setting.d

def shot (i j : ι) (θ P W U R : ℝ) (a : FullPhase ι × Space) :=
  a ∈ test i j θ P U R ∧ ‖a.1.1 j-a.1.1 i‖ ≤ U ∧ ‖a.1.2 j-a.1.2 i + θ • a.2‖ ≤ W

theorem of_bound (hm : ∀ l, 0 < m l) (hc : Fintype.card ι = k+3)
    (hk : k+2 ≤ d) (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s) (hb : 0 < B) (ht : θ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W L U P R S : ℝ, 0 < W → 0 < L → L ≤ 4*W → 0 < U → 0 < P →
      0 < R → 0 < S →
      volume {a : FullPhase ι × Space | a.1 ∈ adjacent m i j s B W L U R ∧ shot s i θ P W U S a} ≤
        ENNReal.ofReal (C * P^d * W^(k*(k+1)+(k+1)+2) * (R*S/P)^(k+1)) := by
  obtain ⟨C,hC,h⟩ := adjacent_volume hm hc hk hij his hjs hb
  have hf := fee_nn θ
  refine ⟨fee θ*C,by positivity,fun W L U P R S hw hl hlw hu hp hr hs => ?_⟩
  refine (charge (i := s) (j := i) (show k+1 ≤ d-1 by omega) (by omega)
    hu hp hs ht (h W L U R hw hl hlw hu hr) (fun _ h => ⟨h.1,h.2.1⟩)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ fee θ*P^d*(S/U/P)^(k+1)*(C*W^(k*(k+1)+(k+1)+2)*U^(k+1)*R^(k+1)) := by
      gcongr; exact min_le_right ..
    _ = _ := by rw [div_pow,div_pow,div_pow,mul_pow R]; field_simp

omit [DecidableEq ι] in
lemma pair_charge {A : ℝ} {T : Set (FullPhase ι × Space)} (hk : k ≤ d-1) (hd : 1 ≤ d)
    (hu : 0 < U) (hv : 0 < V) (hp : 0 < P) (hr : 0 < R) (hs : 0 < S) (ht : θ ≠ 0)
    (h : volume (target m i j s B W U V R S) ≤ ENNReal.ofReal A)
    (ha : ∀ a ∈ T, Frame m B W a.1 ∧ shot i j θ P W U R a ∧ shot i s θ P W V S a) :
    volume T ≤ ENNReal.ofReal (fee θ*P^d*(min (R/U) (S/V)/P)^k * A) := by
  have hh : ∀ a ∈ T, a.1 ∈ target m i j s B W U V R S := by
    intro a ham
    obtain ⟨hf,hj,hs'⟩ := ha a ham
    refine ⟨hf,a.1.2 i - θ • a.2,?_⟩
    rw [sub_sub_eq_add_sub,sub_sub_eq_add_sub,add_sub_right_comm,add_sub_right_comm (a.1.2 s)]
    exact ⟨⟨hj.1.1,hj.2.1,hj.2.2,hj.1.2.2⟩,hs'.1.1,hs'.2.1,hs'.2.2,hs'.1.2.2⟩
  have hf := fee_nn θ
  by_cases hA : 0 ≤ A
  · rcases le_total (R/U) (S/V) with hl|hl
    · rw [min_eq_left hl]
      refine (charge hk hd hu hp hr ht h (fun a h => ⟨hh a h,(ha a h).2.1.1⟩)).trans ?_
      gcongr; exact min_le_right ..
    · rw [min_eq_right hl]
      refine (charge hk hd hv hp hs ht h (fun a h => ⟨hh a h,(ha a h).2.2.1⟩)).trans ?_
      gcongr; exact min_le_right ..
  refine (charge hk hd hu hp hr ht h (fun a h => ⟨hh a h,(ha a h).2.1.1⟩)).trans ?_
  rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hA))]
  exact bot_le

def both (m : ι → ℝ) (i j s : ι) (B W P θ U V R S : ℝ) :=
  {a : FullPhase ι × Space | Frame m B W a.1 ∧ shot i j θ P W U R a ∧ shot i s θ P W V S a}

omit [Setting] in
lemma min_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a b ^ 3 * max a b ≤ a^2*b^2 := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ a^2*b by positivity)]
  · rw [min_eq_right h,max_eq_left h]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ a*b^2 by positivity)]

theorem pair_three (hm : ∀ l, 0 < m l) (hc : Fintype.card ι = 4)
    (hk : 4 ≤ d) (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s) (hb : 0 < B) (ht : θ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W P U V R S : ℝ, 0 < W → 0 < P → 0 < U → U ≤ V → U ≤ 4*W →
      0 < R → 0 < S →
      volume (both m i j s B W P θ U V R S) ≤
        ENNReal.ofReal (C * P^d * W^7 * (R*S)^2 / P^3) := by
  obtain ⟨C,hC,h⟩ := target_volume (k := 1) hm hc (by omega) hij his hjs hb
  have hf := fee_nn θ
  refine ⟨4*fee θ*C,by positivity,fun W P U V R S hw hp hu huv huw hr hs => ?_⟩
  have hv := hu.trans_le huv
  let Q := min W (max (R/U) (S/V))
  have hq : 0 < Q := by unfold Q; positivity
  have h₀ : R ≤ U*Q ∨ Q = W := by
    unfold Q
    rcases le_total W (max (R/U) (S/V)) with hh|hh
    · exact Or.inr (min_eq_left hh)
    rw [min_eq_right hh,mul_comm]
    exact Or.inl ((div_le_iff₀ hu).mp (le_max_left ..))
  have h₁ : S ≤ V*Q ∨ Q = W := by
    unfold Q
    rcases le_total W (max (R/U) (S/V)) with hh|hh
    · exact Or.inr (min_eq_left hh)
    rw [min_eq_right hh,mul_comm]
    exact Or.inl ((div_le_iff₀ hv).mp (le_max_right ..))
  have ha := h W U V R S Q hw hu huv hq (min_le_left ..) h₀ h₁
  refine (pair_charge (show 3 ≤ d-1 by omega) (by omega) hu hv hp hr hs ht ha (fun _ h => h)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  let A := fee θ * P^d * C * W^6 * V^2 * U^2 / P^3
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ = A * U * (min (R/U) (S/V)^3 * Q) := by
      change fee θ * P^d * _ * (C * W^6 * V^2 * U^3 * Q^1) = _
      unfold A; ring
    _ ≤ A * (4*W) * ((R/U)^2*(S/V)^2) := by
      have h₃ := (mul_le_mul_of_nonneg_left (show Q ≤ max (R/U) (S/V) from min_le_right ..)
        (show 0 ≤ min (R/U) (S/V)^3 by positivity)).trans (min_three (by positivity) (by positivity))
      exact mul_le_mul (by gcongr) h₃ (by positivity) (by positivity)
    _ = _ := by unfold A; field_simp

theorem pair_four (hm : ∀ l, 0 < m l) (hc : Fintype.card ι = 5)
    (hk : 7 ≤ d) (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s) (hb : 0 < B) (ht : θ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W P U V R S : ℝ, 0 < W → 0 < P → 0 < U → U ≤ V → U ≤ 4*W →
      0 < R → 0 < S →
      volume (both m i j s B W P θ U V R S) ≤
        ENNReal.ofReal (C * P^d * W^14 * (R*S)^3 / P^6) := by
  obtain ⟨C,hC,h⟩ := target_volume (k := 2) hm hc (by omega) hij his hjs hb
  have hf := fee_nn θ
  refine ⟨4*fee θ*C,by positivity,fun W P U V R S hw hp hu huv huw hr hs => ?_⟩
  have hv := hu.trans_le huv
  have ha := h W U V R S W hw hu huv hw le_rfl (.inr rfl) (.inr rfl)
  refine (pair_charge (show 6 ≤ d-1 by omega) (by omega) hu hv hp hr hs ht ha (fun _ h => h)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  let A := fee θ * P^d * C * W^13 * V^3 * U^3 / P^6
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ = A * U * (min (R/U) (S/V)^3 * min (R/U) (S/V)^3) := by
      change fee θ * P^d * _ * (C * W^11 * V^3 * U^4 * W^2) = _
      unfold A; ring
    _ ≤ A * (4*W) * ((R/U)^3*(S/V)^3) := by
      gcongr
      · exact min_le_left ..
      · exact min_le_right ..
    _ = _ := by unfold A; field_simp

end SixSeven.Flight.Twin
