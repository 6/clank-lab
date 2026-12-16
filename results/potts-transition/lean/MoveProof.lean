import MoveFinish
import MoveParams
import MoveTravel

/- Delivery to a common separated grid and the finite wired claim. -/
namespace Potts.FlowTest
open Cut Network SliceFinite
open scoped Classical
variable {d N Q s k : Nat}

variable {q : Nat} {bs rs : List (V d)}
private theorem lit (N : Nat) (xs : List (V d)) (j : Fin q) (σ : V d → Fin q) :
    total xs (fun x => lamp j σ (wrap N x)) =
      ↑((xs.filter fun x => σ (wrap N x) == j).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : σ (wrap N x) = j <;>
      simp [total,lamp,h,Rat.natCast_add,Rat.add_comm,Rat.zero_add] at ih ⊢ <;>
      grind

private theorem initial (N : Nat) (bs : List (V d)) (j : Fin q) (σ : V d → Fin q) :
    paySites (unitMass d 0) (bases bs 0) (fun x => lamp j σ (wrap N x)) =
      ↑(source N bs j σ) := by
  have h (b : V d) : total (hist b 0) (fun x => lamp j σ (wrap N x)) =
      ↑(colourCount N σ b j) := lit _ _ _ _
  have hu : unitMass d 0 = ↑(strength d) := by
    change (strength d : Rat) / 1 = _
    rw [Rat.div_def,show (1:Rat)⁻¹=1 by decide +kernel,Rat.mul_one]
  unfold paySites bases source
  rw [sum_blocks,hu]
  simp only [h]
  induction bs with
  | nil => exact Rat.mul_zero _
  | cons b bs ih =>
    simp only [total,List.map_cons,List.sum_cons,Rat.natCast_add,Rat.natCast_mul,Rat.mul_add] at ih ⊢
    rw [ih]

private theorem complete (hd : 1000000000 ≤ d) (hrs : 0 < rs.length) (j : Fin q)
    (hl : Link N (energy d bs.length) (91/100 + 1/20)
      (paySites (unitMass d 0) (bases bs 0))
      (fun p => (↑(routes d bs.length 6) : Rat) * paySites (unitMass d 6 / ↑rs.length) rs p)) :
    Transport N bs rs j := by
  obtain ⟨ls,hcost,hv,hpay⟩ := hl
  apply transport_of_layers ls (Rat.le_trans hcost (by decide +kernel)) hv
  intro σ
  rw [hpay,initial]
  have mark : total rs (fun x => lamp j σ (wrap N x)) = ↑(marksAt N rs j rs.length σ) := by
    rw [marksAt,List.take_length]
    exact lit _ _ _ _
  simp only [paySites]
  rw [mark,Rat.natCast_mul (bs.length*strength d*(2*d))]
  have hp := Rat.natCast_pos.mpr hrs
  have cancel := Rat.div_mul_cancel (a:=unitMass d 6) (show (rs.length:Rat) ≠ 0 by grind)
  have := route_mass hd bs.length 6
  grind

theorem delivery (hd : 1000000000 ≤ d) : Delivery d := by
  intro t n N Q r bs a o hbs hsep hthin ha hN hQ hfit hq hsize hlen q j _
  obtain ⟨us,hu,hspread⟩ := spread hd hthin hsep r ha
  let rs := us.map (place o (2*n+3))
  have hr : us.length = rs.length := by simp [rs]
  have hrs : rs.length = (2^r)^6 := hr.symm.trans hu.2.1
  refine ⟨rs,hrs.symm ▸ hlen,grid_sep hu hfit,?_⟩
  have ht : ∀ x ∈ bases bs 6, ∃ k ≤ Q, Travel a N k (us.map (place x 1)) rs := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    have h₁ := hist_dist (by decide) hx
    have := geometry_dist_triangle a b x
    have := geometry_dist_triangle x b o
    have := Describe.distSymm x b
    have := hN b hb
    have := hQ b hb
    have := Nat.mul_le_mul_right (2^r) (Nat.mul_le_mul_right (2*n+3) (show 6≤d by omega))
    obtain ⟨k,hk,ht⟩ := terminal_travel (a:=a) (b:=x) (o:=o) (N:=N) (c:=2*n+3)
      hu (by omega) (by omega)
    exact ⟨k,by omega,ht⟩
  have hb := List.length_pos_iff.mpr hbs
  have hh : 0 < routes d bs.length 6 := Nat.mul_pos (Nat.mul_pos hb (by omega)) (Nat.pow_pos (by omega))
  obtain ⟨hf,he⟩ := finish_cost hh hq
  have hs : 0<2^r := Nat.pow_pos (by decide)
  have hm : 0 ≤ unitMass d 6 / ↑us.length :=
    divnn (unit_nn hd 6) (Rat.natCast_pos.mpr (by rw [hu.2.1]; exact Nat.pow_pos hs))
  have hlast := travel_all (B:=energy d bs.length) ht hm hf
    (by rw [hu.2.1]; exact fee_end hd hb hs hq hsize)
  rw [bases_length hd (by decide),he] at hlast
  have hl := hspread.join hlast
  rw [hr] at hl
  exact complete hd (by rw [hrs]; exact Nat.pow_pos hs) j hl

theorem transports (hd : 1000000000 ≤ d) : Inputs d q :=
  inputs_of_delivery hd (delivery hd)

theorem wired (hd : 1000000000 ≤ d) (hq : 3 ≤ q) : Claim d q :=
  main_of_inputs hd hq (transports hd)

#print axioms delivery
#print axioms transports
#print axioms wired
end Potts.FlowTest
