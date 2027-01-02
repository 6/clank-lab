import Main.ExitCost
import Main.Intervals

/-! The deterministic continuation on the last crossing and the estimate
of the outgoing integral are separate obligations. -/
noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Filter Binding
open scoped RealInnerProductSpace ENNReal Topology

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

structure Depart (v C : ℝ) (t : Triple n) (q u : Config (Fin n)) : Prop where
  pair : t.Closest q
  direction : 0 < ⟪t.x q,t.px hm u⟫ + ⟪t.y hm q,t.p hm u⟫
  slab : t.S hm q ∈ Icc (s n v) (2*s n v)
  separated : t.Qge hm q (qScale n v)
  spin : ∀ i j, |t.spin hm q u i j| ≤ C * lam n v
  positions : t.OuterBound hm q (C*v)
  velocities : t.OuterBound hm u (C*v)
  hard : t.e hm q u ≤ -(0.3*v^2)
  speed : ‖t.p hm u‖ ∈ Icc (0.3*speedCut v) (C*v)

/-- Single-scale consequence needed from the dyadic flight estimate. -/
def FlightBound (M T C : ℝ) : Prop :=
  ∃ (G : ℝ → FullPhase (Fin n) → ℝ≥0∞) (ρ : ℝ → ℝ) (D : ℝ → Set (FullPhase (Fin n))),
    Tendsto ρ atTop (𝓝 0) ∧ Tendsto (fun v => volume (D v)) atTop (𝓝 0) ∧
    ∀ᶠ v in atTop, (∀ t q u, Depart hm v C t q u →
      ENNReal.ofReal (‖t.p hm u‖ / s n v * (‖t.p hm u‖ / v)^2) ≤ G v (q,u)) ∧
      ∀ z ∈ Ending m M T, z ∉ D v → ∀ τ ∈ Icc 0 T, ∀ q u : ℝ → Config (Fin n),
        (q 0,u 0) = z → Regular m q u (Icc 0 τ) →
        (∫⁻ t in Icc 0 τ, G v (q t,u t)) ≤ ENNReal.ofReal (ρ v)

/-- Remain in the outgoing window at comparable momentum, or spend
enough time on the slow crossing. The label is fixed on the fast part. -/
def LastCrossing (v C K : ℝ) (q u : ℝ → Config (Fin n)) (b : Visit n) (w : Triple n) : Prop :=
  let p := ‖w.p hm (u b.exit)‖
  (p ≤ speedCut v ∧ s n v ≤ K * speedCut v * (b.exit - b.entry)) ∨
  (speedCut v < p ∧ ∃ a ∈ Ico b.entry b.exit, s n v ≤ K * p * (b.exit - a) ∧
    ∀ t ∈ Ioc a b.exit, Depart hm v C w (q t) (u t) ∧ p/2 ≤ ‖w.p hm (u t)‖)

def ExitLaw (C T : ℝ) (η : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ v in atTop,
    ∀ {r : ℕ} (V : Fin r → Visit n) (τ : ℝ) (q u : ℝ → Config (Fin n)),
      Schedule hm v C (η v) T τ q u V → ∀ i, ∀ w : Triple n,
      (V i).triple.Same w → w.Closest (q (V i).exit) →
      w.e hm (q (V i).exit) (u (V i).exit) < -0.6*v^2 →
      LastCrossing hm v C K q u (V i) w

theorem crossing_cost {v C K : ℝ} (hv : 1 ≤ v) (hk : 0 < K)
    {q u : ℝ → Config (Fin n)} {b : Visit n} {w : Triple n} (ht : b.entry ≤ b.exit)
    (hc : LastCrossing hm v C K q u b w)
    {G : FullPhase (Fin n) → ℝ≥0∞}
    (hg : ∀ t x y, Depart hm v C t x y →
      ENNReal.ofReal (‖t.p hm y‖ / s n v * (‖t.p hm y‖ / v)^2) ≤ G (x,y))
    {B : ℝ} (hp : 0 ≤ B)
    (hB : (∫⁻ t in Ioc b.entry b.exit, G (q t,u t)) ≤ ENNReal.ofReal B) :
    (max (speedCut v) ‖w.p hm (u b.exit)‖)^2/v^2 ≤
      (8*K) * ((b.exit - b.entry) * slow n v + B) := by
  have hv' : 0 < v := by linarith
  have hs := s_pos n hv'
  have hd : 0 ≤ (b.exit - b.entry) * slow n v :=
    mul_nonneg (sub_nonneg.mpr ht) (by unfold slow; positivity)
  rcases hc with ⟨hw,hl⟩ | ⟨hw,a,ha,hl,hh⟩
  · rw [max_eq_left hw]
    exact (slow_bound hv' hl).trans
      (mul_le_mul (by linarith) (le_add_of_nonneg_right hp) hd (by positivity))
  rw [max_eq_right hw.le]
  let p := ‖w.p hm (u b.exit)‖
  have hpos : 0 < p := (cut_pos hv').trans hw
  let L := (p/2) / s n v * ((p/2) / v)^2
  have hL : 0 ≤ L := by unfold L; positivity
  have hlow : (∫⁻ _t in Ioc a b.exit, ENNReal.ofReal L) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ ((lintegral_mono_set (Ioc_subset_Ioc_left ha.1)).trans hB)
    refine setLIntegral_mono' measurableSet_Ioc fun t h => ?_
    obtain ⟨hd',hp'⟩ := hh t h
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hg _ _ _ hd')
    unfold L
    gcongr
  rw [setLIntegral_const,Real.volume_Ioc, ← ENNReal.ofReal_mul hL] at hlow
  have hl' := (ENNReal.ofReal_le_ofReal_iff hp).mp hlow
  calc
    _ = 8*K * (L * (s n v/(K*p))) := by change p^2/v^2 = _; unfold L; field_simp; ring
    _ ≤ 8*K * (L * (b.exit-a)) := by
      have ht' := (div_le_iff₀' (by positivity : 0 < K*p)).mpr hl
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (hl'.trans (le_add_of_nonneg_left hd)) (by positivity)

end SixSeven
