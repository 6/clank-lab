import RateFactors
import RateBill
import RateWidth
import NearBudget

/-! Each clock stamp is charged at rate ν/τ, there are at most
span/ν stamps, and a row costs a multiple of τ/D. Cancel both
meshes before taking any limits. -/
namespace Traffic.V2.Dyadic
noncomputable section
open Real DyadLaw Finset

def payment (F time ratio strip coeff : ℝ) := F * time * exp 1 * ratio * strip * coeff

private theorem cancel_mesh {ν τ s D u p X t B G F n A : ℝ}
    (hν : 0 < ν) (hτ : 0 < τ) (hs : 0 < s) (hD : 0 < D) (he : D*s = τ)
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hF : 0 ≤ F) (hX : 0 ≤ X) (hG : 0 ≤ G)
    (hA : u*X ≤ n*A) (ht : p ≤ t) (hb : B ≤ s*G) :
    ν/τ * F * (u * (p/ν * max (exp 1 * (X*B)) 0)) ≤ payment F t (n/D) A G := by
  have hm : max (exp 1 * (X*B)) 0 ≤ exp 1 * (X*(s*G)) :=
    max_le (by gcongr) (by positivity)
  have ht0 := hp.trans ht
  calc
    _ ≤ ν/τ * F * (u * (t/ν * (exp 1 * (X*(s*G))))) := by gcongr
    _ = (F*t*exp 1/D*G) * (u*X) := by rw [← he]; field_simp
    _ ≤ (F*t*exp 1/D*G) * (n*A) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    _ = _ := by unfold payment; ring

namespace Data
variable {d : Data} {a : Scale d} {K L W : ℕ} {t v : ℝ}

def Scale.limitPay (a : Scale d) (K L W : ℕ) (t F time : ℝ) :=
  payment F time ((n d.N:ℝ)/d.T.D) (stripRate d.N K d.η) (a.coeff K L W t)

theorem Scale.BillOK.pay (H : a.BillOK K L W t v)
    (hc : a.c ≤ 1) {F p time : ℝ} (hF : 0 ≤ F) (hp : 0 ≤ p) (ht : p ≤ time)
    (X : ℕ → ℝ) (hx : ∀ i, 0 ≤ X i) (hx' : ∀ i, X i ≤ a.nearWidth K (d.q i)) :
    (stages d.N).avg (fun i => d.C.ν/d.C.τ * F * ((2:ℝ)^i *
      (p/d.C.ν * max (exp 1 * (X i*a.bill K L (k d.N i) W t v)) 0))) ≤
      a.limitPay K L W t F time := by
  rw [← (stages d.N).const (a.limitPay K L W t F time)]
  apply Law.mono
  intro i hi
  have hi' : i ≤ d.N := Nat.le_of_lt_succ (mem_range.mp hi)
  have hD : 0 < (d.T.D:ℝ) := by exact_mod_cast d.T.hD
  exact cancel_mesh d.sizes.hν d.sizes.ht d.T.small_pos hD d.T.step
    (by positivity) hp hF (hx i) H.coeff_nn
    ((mul_le_mul_of_nonneg_left (hx' i) (by positivity : 0 ≤ (2:ℝ)^i)).trans
      (a.strip_width K hc hi')) ht (H.bill_le i)

theorem Scale.BillOK.near (H : a.BillOK K L W t v) (r : ℝ)
    (hc : a.c ≤ 1) (hν : d.C.ν ≤ 1) {F : ℝ} (hF : 0 ≤ F) :
    a.nearBudget K L W t v r (d.C.ν/d.C.τ * F) ≤
      a.limitPay K L W t F (duration d.δ r) := by
  have hp : 0 ≤ d.nearSpan r := add_nonneg (abs_nonneg _) d.sizes.hν.le
  exact H.pay hc hF hp (d.nearSpan_le r hν) (fun i => a.nearWidth K (d.q i))
    (fun i => (a.width_pos ..).le) (fun _ => le_rfl)

theorem Scale.BillOK.mixed (H : a.BillOK K L W t v) (r : ℝ)
    (hc : a.c ≤ 1) (hν : d.C.ν ≤ 1) (hF : 0 ≤ mixRate d.δ r) :
    a.mixedBudget K L W t v r ≤ a.limitPay K L W t (mixRate d.δ r) (duration d.δ d.δ) := by
  have hp : 0 ≤ d.span := add_nonneg (abs_nonneg _) d.sizes.hν.le
  unfold mixedBudget
  rw [mixRate_eq]
  exact H.pay hc hF hp (d.span_le hν) (fun _ => 2) (fun _ => zero_le_two)
    (fun i => a.width_two K (d.q i))

end Data
end
end Traffic.V2.Dyadic

#print axioms Traffic.V2.Dyadic.Data.Scale.BillOK.near
#print axioms Traffic.V2.Dyadic.Data.Scale.BillOK.mixed
