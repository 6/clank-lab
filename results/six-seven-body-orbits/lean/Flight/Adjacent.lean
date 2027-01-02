import Flight.CommonTarget

/-! # One ordinary edge and an incident short position

In pair coordinates, add a fixed multiple of the penultimate position to
the last one when the extra position is shorter than the marked edge.
This leaves the small conjugate momentum unchanged. -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal
set_option synthInstance.maxSize 3072
variable [Setting] {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {m : ι → ℝ} {i j s : ι} {B W U L Q : ℝ}

def adjacent (m : ι → ℝ) (i j s : ι) (B W L U R : ℝ) :=
  {z : FullPhase ι | Frame m B W z ∧ ‖z.1 s - z.1 i‖ ≤ U ∧
    Annulus L W R (z.1 j - z.1 i) (z.2 j - z.2 i)}

def coeff (r L U : ℝ) := if U ≤ L then r⁻¹ else 0

lemma short {r : ℝ} {x y : Space} (hr : 0 < r) (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ U) :
    ‖y - r • x‖ ≤ (1+r)*max U L ∧
    ‖x + coeff r L U • (y - r • x)‖ ≤ (1+r⁻¹)*min U L := by
  have hu := (norm_nonneg _).trans hy
  have hl := (norm_nonneg _).trans hx
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,add_mul,one_mul]
    exact add_le_add (hy.trans (le_max_left ..))
      (mul_le_mul_of_nonneg_left (hx.trans (le_max_right ..)) hr.le)
  unfold coeff
  split_ifs with h
  · rw [smul_sub,inv_smul_smul₀ hr.ne',add_sub_cancel, min_eq_left h,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),add_mul,one_mul]
    exact le_add_of_nonneg_of_le hu (mul_le_mul_of_nonneg_left hy (by positivity))
  · rw [zero_smul,add_zero,min_eq_right (le_of_not_ge h),add_mul,one_mul]
    exact hx.trans (le_add_of_nonneg_right (by positivity))

lemma adj_columns (e : Fin (k+2) ≃ {l // l ≠ i}) (hj : (e (b k)).val = j)
    (hs : (e (a k)).val = s) (hm : ∀ l, 0 < m l) (z : FullPhase ι) (x : ℝ)
    (hw : 0 < W) (hx : ‖z.1 j-z.1 i‖ ≤ L) (hy : ‖z.1 s-z.1 i‖ ≤ U)
    (h : aligned W Q x (z.1 j-z.1 i) (z.2 j-z.2 i)) :
    let r := frac m i j
    let p := reduced m i j
    let t := slopes k (p*x) 0
    let w := cols e r m z
    let y := mix (b k) (a k) (coeff r L U) (tilt t w)
    (∀ l, ‖t l • w.1 l‖ ≤ (4*p)*W) ∧
      ‖y.1 (a k)‖ ≤ (1+r)*max U L ∧ ‖y.1 (b k)‖ ≤ (1+r⁻¹)*min U L ∧
      ‖y.2 (b k)‖ ≤ 3*p*Q := by
  have hi := hm i
  have hj' := hm j
  have hp : 0 < reduced m i j := by unfold reduced; positivity
  have hr : 0 < frac m i j := by unfold frac; positivity
  have h₁ : (cols e (frac m i j) m z).1 (b k) = z.1 j - z.1 i := by
    simp only [cols,Relative.shear,linear,LinearMap.coe_mk,AddHom.coe_mk,ite_true,hj]
  have h₂ : (cols e (frac m i j) m z).1 (a k) =
      z.1 s-z.1 i - frac m i j • (z.1 j-z.1 i) := by
    simp only [cols,Relative.shear,linear,LinearMap.coe_mk,AddHom.coe_mk,ab,ite_false,hj,hs]
  have h₃ : (cols e (frac m i j) m z).2 (b k) = reduced m i j • (z.2 j - z.2 i) :=
    edge_momentum e hj hm z
  dsimp only
  constructor
  · intro l
    simp only [slopes,ite_self]
    split_ifs with hl
    · rw [hl,h₁,mul_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
      nlinarith only [mul_le_mul_of_nonneg_left h.2 hp.le]
    · rw [zero_smul,norm_zero]; positivity
  simp only [mix,tilt,slopes,LinearMap.coe_mk,AddHom.coe_mk,ab,ab.symm,ite_true,ite_false,
    h₁,h₂,h₃]
  obtain ⟨hu,hv⟩ := short hr hx hy
  refine ⟨hu,hv,?_⟩
  rw [mul_smul,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  nlinarith only [mul_le_mul_of_nonneg_left h.1 hp.le]

omit [Setting] in
lemma adj_cost {r p D R : ℝ} (k : ℕ) (hp : 0 < p) (hr : 0 < r) (hd : 0 ≤ D)
    (hw : 0 < W) (hu : 0 < U) (hl : 0 < L) (hlw : L ≤ 4*W) (hq : 0 < Q) (hR : L*Q ≤ R) :
    5*W/Q * (D*W^(k*(k+1))*((1+r)*max U L*W)^(k+1)*((1+r⁻¹)*min U L*(3*p*Q))^(k+2)) ≤
    20*D*(1+r)^(k+1)*((1+r⁻¹)*(3*p))^(k+2)*W^(k*(k+1)+(k+1)+2)*U^(k+1)*R^(k+1) := by
  calc
    _ = 5*D*(1+r)^(k+1)*((1+r⁻¹)*(3*p))^(k+2)*W^(k*(k+1)+(k+1)+1)*
        U^(k+1)*(L*Q)^(k+1)*min U L := by
      rcases le_total U L with h|h
      · rw [max_eq_right h,min_eq_left h]
        simp only [mul_pow,pow_add]
        field_simp
      · rw [max_eq_left h,min_eq_right h]
        simp only [mul_pow,pow_add]
        field_simp
    _ ≤ 5*D*(1+r)^(k+1)*((1+r⁻¹)*(3*p))^(k+2)*W^(k*(k+1)+(k+1)+1)*
        U^(k+1)*R^(k+1)*(4*W) := by
      have : 0 < R := (mul_pos hl hq).trans_le hR
      have := (min_le_right U L).trans hlw
      gcongr
    _ = _ := by simp only [pow_add]; ring

set_option maxHeartbeats 1200000 in
theorem adjacent_volume (hm : ∀ l, 0 < m l) (hc : Fintype.card ι = k+3)
    (hk : k+2 ≤ Setting.d) (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W L U R : ℝ, 0 < W → 0 < L → L ≤ 4*W → 0 < U → 0 < R →
      volume (adjacent m i j s B W L U R) ≤ ENNReal.ofReal
        (C * W^(k*(k+1)+(k+1)+2) * U^(k+1) * R^(k+1)) := by
  have hi := hm i
  have hj := hm j
  let p := reduced m i j
  let r := frac m i j
  have hp : 0 < p := by unfold p reduced; positivity
  have hr : 0 < r := by unfold r frac; positivity
  obtain ⟨e,ej,es⟩ := indices hc hij his hjs
  have ht := transfer e r hm hc hk hb (by positivity : 0 ≤ 4*p) ab.symm
  obtain ⟨C,hC,hc'⟩ := ht 0
  obtain ⟨D,hD,hd⟩ := ht r⁻¹
  refine ⟨20*(C+D)*(1+r)^(k+1)*((1+r⁻¹)*(3*p))^(k+2),by positivity,
    fun W L U R hw hl hlw hu hR => ?_⟩
  let Q := min (R/L) W
  have hq : 0 < Q := by unfold Q; positivity
  have hqr : L*Q ≤ R := by rw [mul_comm]; exact (le_div_iff₀ hl).mp (min_le_left ..)
  have hlq : R ≤ L*Q ∨ Q = W := by
    rcases le_total (R/L) W with h|h
    · left; unfold Q; rw [min_eq_left h,mul_div_cancel₀ _ hl.ne']
    · exact Or.inr (min_eq_right h)
  obtain ⟨N,f,hn,hf⟩ := slope_grid hl hw hq (min_le_right ..) hlq
  let F (n : ℕ) (z : FullPhase ι) := aligned W Q (f n) (z.1 j-z.1 i) (z.2 j-z.2 i)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (adj_cost k hp hr (add_nonneg hC hD) hw hu hl hlw hq hqr))
  apply grid_cost hn F
  · exact fun z h => hf _ _ h.2.2
  intro n
  let t := slopes k (p*f n) 0
  let S := {z ∈ adjacent m i j s B W L U R | F n z}
  have hz : ∀ z ∈ S, let y := cols e r m z
                      let w := mix (b k) (a k) (coeff r L U) (tilt t y)
                      Frame m B W z ∧ (∀ l, ‖t l • y.1 l‖ ≤ 4*p*W) ∧
                        ‖w.1 (a k)‖ ≤ (1+r)*max U L ∧ ‖w.1 (b k)‖ ≤ (1+r⁻¹)*min U L ∧
                        ‖w.2 (b k)‖ ≤ 3*p*Q :=
    fun z h => ⟨h.1.1,adj_columns e ej es hm z _ hw h.1.2.2.2.1 h.1.2.1 h.2⟩
  unfold coeff at hz
  split_ifs at hz
  · refine (hd _ _ _ _ t S hw (by positivity) (by positivity) (by positivity) hz).trans ?_
    gcongr; linarith
  · refine (hc' _ _ _ _ t S hw (by positivity) (by positivity) (by positivity) hz).trans ?_
    gcongr; linarith

end SixSeven.Flight.Twin
