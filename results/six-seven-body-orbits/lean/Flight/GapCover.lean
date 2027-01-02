import Flight.GapGrid

/-! # Cancel the inverse slope gap by the number of grid pairs -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {i j l : ι}
    {B W U V P Q D t s R S : ℝ}

def cell (m : ι → ℝ) (i j l : ι) (B W U V P Q D : ℝ) :=
  {z : FullPhase ι | Frame m B W z ∧ ‖z.1 j-z.1 i‖ ≤ U ∧ ‖z.1 l-z.1 i‖ ≤ V ∧
    ∃ t s : ℝ, |t| * U ≤ 2*W ∧ |s| * V ≤ 2*W ∧
      ‖(z.2 j-z.2 i) - t • (z.1 j-z.1 i)‖ ≤ 2*P ∧
      ‖(z.2 l-z.2 i) - s • (z.1 l-z.1 i)‖ ≤ 2*Q ∧
      D/2 < max (max P Q) (|s-t| * min U V) ∧ |s-t| * min U V ≤ D}

lemma round_slope {x u : Space} (hx : ‖x‖ ≤ U) (he : ‖u - t • x‖ ≤ 2*P)
    (hs : |t-s| * U ≤ P/4) : ‖u - s • x‖ ≤ 6*P := by
  have h := (norm_nonneg _).trans he
  rw [show u - s • x = (u - t • x) + (t-s) • x by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg (t-s))]

omit [Setting] in
lemma cell_cost (k : ℕ) {C : ℝ} (hc : 0 ≤ C) (hw : 0 < W) (hu : 0 < U) (hv : 0 < V)
    (hp : 0 < P) (hq : 0 < Q) (hd : 0 < D) (hU : U ≤ 4*W) (hR : U*P ≤ R) (hS : V*Q ≤ S) :
    17*W/P*(17*D/Q)*(C*W^(k*(k+1))*(max V U*D)^(k+1)*(min U V*P*Q/D)^(k+2)) ≤
      1156*C*W^(k*(k+1)+2)*(R*S)^(k+1) := by
  have h₁ := mul_pos hu hp
  have h₂ := mul_pos hv hq
  have h₃ := h₁.trans_le hR
  have h₄ := h₂.trans_le hS
  calc
    _ = 289*C*W^(k*(k+1))*W*min U V*(U*P*(V*Q))^(k+1) := by
      rcases le_total V U with h|h
      · rw [max_eq_right h,min_eq_right h]
        simp only [pow_add,mul_pow,div_pow]
        field_simp
        ring
      rw [max_eq_left h,min_eq_left h]
      simp only [pow_add,mul_pow,div_pow]
      field_simp
      ring
    _ ≤ 289*C*W^(k*(k+1))*W*(4*W)*(R*S)^(k+1) := by
      have h := (min_le_left U V).trans hU
      gcongr
    _ = _ := by rw [pow_add]; ring

set_option maxHeartbeats 800000 in
lemma cell_price (hm : ∀ u, 0 < m u) (hc : Fintype.card ι = k+3) (hk : k+2 ≤ d)
    (hb : 0 < B) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W U V P Q D R S : ℝ, 0 < W → 0 < U → 0 < V → 0 < P →
      P ≤ Q → Q ≤ W → U ≤ 4*W → U*P ≤ R → V*Q ≤ S → Q ≤ D →
      volume (cell m i j l B W U V P Q D) ≤ ENNReal.ofReal
        (C*W^(k*(k+1)+2)*(R*S)^(k+1)) := by
  obtain ⟨C,hC,h⟩ := fixed_price hm hc hk hb hij hil hjl
  refine ⟨1156*C,by positivity,fun W U V P Q D R S hw hu hv hp hpq hq hU hr hs hd => ?_⟩
  have hQ := hp.trans_le hpq
  have hD := hQ.trans_le hd
  obtain ⟨N,M,f,g,hn,hg⟩ := pair_grid hu hv hp hQ (hpq.trans hq) hq (max_le (hpq.trans hd) hd)
  let J := (Finset.range N) ×ˢ (Finset.range M)
  let E := fun a : ℕ × ℕ => {z ∈ alignedPair m i j l B W U V P Q (f a.1 a.2) (g a.1 a.2) |
    |g a.1 a.2-f a.1 a.2| * min U V ≤ 2*D ∧
      (D ≤ 8*Q ∨ D ≤ 4*(|g a.1 a.2-f a.1 a.2| * min U V))}
  have hsub : cell m i j l B W U V P Q D ⊆ ⋃ a ∈ J, E a := by
    rintro z ⟨hz,hx,hy,t,s,ht,hs',he,hh,hlo,hhi⟩
    obtain ⟨n,hn,m,hm,h₁,h₂,h₃,h₄⟩ := hg t s ht hs' hlo hhi
    rw [max_eq_right hpq] at h₄
    exact mem_iUnion₂.mpr ⟨(n,m),Finset.mem_product.mpr ⟨hn,hm⟩,
      ⟨hz,hx,hy,round_slope hx he h₁,round_slope hy hh h₂⟩,h₃,h₄⟩
  have he (a : ℕ × ℕ) : volume (E a) ≤ ENNReal.ofReal
      (C*W^(k*(k+1))*(max V U*D)^(k+1)*(min U V*P*Q/D)^(k+2)) := by
    rcases (E a).eq_empty_or_nonempty with ha|⟨z,hz⟩
    · rw [ha,measure_empty]; exact bot_le
    exact (measure_mono fun _ h => h.1).trans (h W U V P Q D (f a.1 a.2) (g a.1 a.2)
      hw hu hv hp hpq hd hz.2.1 hz.2.2)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun a _ => he a).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    show J.card = N*M by simp [J],Nat.cast_mul]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hn (by positivity)).trans
    (cell_cost k hC hw hu hv hp hQ hD hU hr hs))

end SixSeven.Flight.Twin
