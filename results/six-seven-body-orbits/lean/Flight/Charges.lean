import Flight.AngularVisit
import Flight.DyadicRate

/-! # Rates on individual separation bins -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter MeasureTheory
open scoped ENNReal

inductive Charge where
  | drift | boundary | slow | fast
  deriving DecidableEq

instance : Fintype Charge := ⟨{.drift,.boundary,.slow,.fast},by intro i; cases i <;> simp⟩

namespace Charge

def top (n : ℕ) : Charge → ℝ
  | drift => -0.40
  | boundary => -gamma n
  | slow | fast => -0.15

def price (n : ℕ) : Charge → ℝ
  | drift => -1
  | boundary => 1
  | slow | fast => 1-eps n-2*a n

def power : Charge → ℕ
  | drift => 2
  | boundary => 1
  | slow | fast => 3

def cap (n : ℕ) : Charge → ℝ
  | drift | boundary => 1-a n/2
  | slow => 0
  | fast => 0.32-a n/2

def extra : Charge → ℕ
  | fast => 1
  | _ => 0

def amount (n : ℕ) (i : Charge) (K v U : ℝ) := K*v^price n i / U^i.power
def radialCap (n : ℕ) (i : Charge) (B v U : ℝ) := B*v^cap n i / U^i.extra

lemma margins {n d : ℕ} (hl : Low n d) (i : Charge) {x : ℝ}
    (hx : -gamma n ≤ x) (hy : x ≤ top n i) :
    0 ≤ cap n i - x*i.extra ∧
    price n i - x*i.power + (x*((n-3:ℕ):ℝ)+offset n+(cap n i-x*i.extra)) ≤ -0.03 := by
  rcases hl with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> cases i <;>
    norm_num [price,cap,extra,top,power,gamma,eps,offset,a] at * <;>
    (try constructor) <;> linarith

lemma bin_bound {n d : ℕ} (hl : Low n d) (i : Charge) {U v B K A : ℝ} (hv : 1 < v)
    (hb : 1 ≤ B) (hk : 0 ≤ K) (ha : 0 ≤ A) (hu : qScale n v ≤ U) (hu' : U ≤ v^top n i) :
    1 ≤ radialCap n i B v U ∧
    amount n i K v U * (A*(2*U)^(n-3)*v^offset n*radialCap n i B v U) ≤
      K*(A*2^(n-3)*B) * v^(-0.03:ℝ) := by
  have hv₀ := zero_lt_one.trans hv
  have hu₀ : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos hv₀ _) hu
  obtain ⟨x,rfl⟩ : ∃ x : ℝ, U = v^x := ⟨_,(Real.rpow_logb hv₀ hv.ne' hu₀).symm⟩
  obtain ⟨hc,hp⟩ := margins hl i ((Real.rpow_le_rpow_left_iff hv).mp hu)
    ((Real.rpow_le_rpow_left_iff hv).mp hu')
  have he : radialCap n i B v (v^x) = B*v^(cap n i-x*i.extra) := by
    rw [radialCap,Real.rpow_sub hv₀,Real.rpow_mul_natCast hv₀.le,mul_div_assoc]
  have he' : amount n i K v (v^x) = K*v^(price n i-x*i.power) := by
    rw [amount,Real.rpow_sub hv₀,Real.rpow_mul_natCast hv₀.le,mul_div_assoc]
  rw [he,he']
  refine ⟨one_le_mul_of_one_le_of_one_le hb (Real.one_le_rpow hv.le hc),?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv.le hp)
    (by have := zero_lt_one.trans_le hb; positivity))
  rw [Real.rpow_add hv₀, Real.rpow_add hv₀,Real.rpow_add hv₀,Real.rpow_mul_natCast hv₀.le,mul_pow]
  exact le_of_eq (by ring)

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {H C B K v U : ℝ}

def charge (H C B K : ℝ) (i : Charge) (v U : ℝ) :=
  tagged (tray d hm H C v (2*U) (radialCap n i B v U)) (amount n i K v U)

def payment (H C B K : ℝ) (i : Charge) :=
  bins (qScale n) (fun v => v^top n i) (charge d hm H C B K i)

lemma small_payment (hl : Low n Setting.d) (h : TrayLaw d hm H C)
    (hb : 1 ≤ B) (hk : 0 ≤ K) (i : Charge) :
    SmallRate (payment d hm H C B K i) := by
  obtain ⟨A,ha,h⟩ := h
  have ht : top n i < 0 := by cases i <;> norm_num [top,gamma]; split <;> norm_num
  have ht' : top n i ≤ 1 + -gamma n := by
    by_cases hn : n=6 <;> cases i <;> norm_num [top,gamma,hn]
  have hb' := zero_lt_one.trans_le hb
  apply small_bins (by positivity : 0 ≤ K*(A*2^(n-3)*B))
  filter_upwards [h,eventually_gt_atTop 1,eventually_power ht 3] with v h hv hv'
  have hv₀ := zero_lt_one.trans hv
  have hq : 0 < qScale n v := Real.rpow_pos_of_pos hv₀ _
  refine ⟨hq,?_,fun U hu hu' => ?_⟩
  · simpa [qScale, Real.rpow_add hv₀] using Real.rpow_le_rpow_of_exponent_le hv.le ht'
  have hu₀ := hq.trans_le hu
  have hU : 2*U < 1 := by rw [Real.rpow_zero] at hv'; linarith
  obtain ⟨hr,hc⟩ := bin_bound hl i hv hb hk ha hu hu'
  have hm' := measurable_tray d hm H C v (2*U) (radialCap n i B v U)
  exact ⟨measurable_const.indicator hm', (tagged_cost hm'
    (by unfold amount; positivity : 0 ≤ amount n i K v U)
    (h _ _ (by positivity) hU hr)).trans (ENNReal.ofReal_le_ofReal hc)⟩

end Charge
end SixSeven.Flight
