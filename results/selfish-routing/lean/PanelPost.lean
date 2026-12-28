import Panel

/-! Eliminate the sheet indices from the transfer inequality. The two
endpoints are separate from the nonnegative mixed increments. -/
namespace Traffic.V2.Ticks
noncomputable section
open Real Finset Transfer Function
variable (T : Ticks) {n : ℕ} {x : Profile (T.grid n).m}
  {i j : Fin (T.grid n).m} {p u v : ℕ}
  (hx : (T.grid n).has x) (hij : i.val + 1 = j.val)
  {F : Profile (T.grid n).m → Profile (T.grid n).m}

local notation "A" => T.panel x i j

include hx hij in
theorem panel_post (hF : Charges (T.grid n) F)
    (hp : 1 ≤ p) (hpu : p ≤ u) (huv : u ≤ v) (hv : v ≤ T.L)
    (he : x i = v*T.τ) {w d : ℕ → ℝ}
    (hw : ∀ l, w l = l*T.τ * d l) (hn : w (T.L+1) = 0) (hd : ∀ l, 0 ≤ d l)
    {δ r : ℝ} (hδ : 0 < δ) (hpin : (p:ℝ)*T.τ ≤ 3*r/2) (ht : T.τ ≤ r/2)
    (hend : δ/4 ≤ ((u:ℝ)+1)*T.τ) (hr : 8*r ≤ δ) :
    log (δ/(8*r)) * ((∑ l ∈ Icc 2 T.L, w l *
      (F (update x j (l*T.τ)) j - F (update x j (((l-1:ℕ):ℝ)*T.τ)) j)) -
        (A).drop F w p v) ≤
      (A).top F d u + (A).bottom F d p + (A).crossing F d p u := by
  have hL : p + (v-p) ≤ T.L := by omega
  have hV : 1 + (T.L-1) ≤ T.L := by omega
  let S := T.sheet hx hij hp (le_rfl : 1 ≤ 1) hL hV
  have hwe (b : ℕ) (_ : b < T.L-1) : w (b+2) = (S.q b + T.τ) * d (b+2) := by
    rw [hw, show S.q b = _ from T.sheet_q hx hij hp (le_rfl : 1 ≤ 1) hL hV b]
    push_cast
    ring
  have hne : w (T.L-1+2) = 0 := by rwa [show T.L-1+2 = T.L+1 by omega]
  have hv' : x i = ((p:ℝ) + ((v-p:ℕ):ℝ))*T.τ := by
    rw [he,Nat.cast_sub (by omega : p ≤ v)]
    ring
  have hu' : δ/4 ≤ ((p:ℝ) + ((u-p:ℕ):ℝ) + 1)*T.τ := by
    rw [Nat.cast_sub hpu,show (p:ℝ) + ((u:ℝ) - p) = (u:ℝ) by ring]
    exact hend
  have h := T.sheet_post hx hij hp (le_rfl : 1 ≤ 1) hL hV hF
    (w := fun b => w (b+2)) (d := fun b => d (b+2)) hwe hne (fun _ _ => hd _)
    (show u-p ≤ v-p by omega) hδ hpin ht hu' hr
  rw [T.sheet_last_charge hx hij hp hL hV hv',T.panel_drop] at h
  refine h.trans_eq ?_
  rw [Panel.top, Panel.bottom, Panel.crossing, ← sum_add_distrib, ← sum_add_distrib,
    sum_Ico_eq_sum_range]
  refine sum_congr rfl fun b _ => ?_
  rw [T.panel_I,T.panel_I,Nat.add_sub_of_le hpu,Nat.add_zero, mul_add,
    sum_Ico_eq_sum_range, show 1+b+1 = b+2 by omega]
  simp only [T.panel_cross]
  rfl

end
end Traffic.V2.Ticks

#print axioms Traffic.V2.Ticks.panel_post
