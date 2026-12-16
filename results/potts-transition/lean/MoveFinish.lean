import MoveDyadic

/- Translate and stretch each base separately, paying once per history. -/
namespace Potts.FlowTest
open Cut Network SliceFinite
open scoped Classical
variable {d N Q s k : Nat}

variable {a : V d} {xs ys zs us : List (V d)} {B fee m : Rat}

theorem travel_link (ht : Travel a N k xs ys)
    (hm : 0 ≤ m) (hf : 0 < fee)
    (hc : (↑(1 : Nat) : Rat) * m * (xs.length * m) ≤ B * fee * fee) :
    Link N B (k*fee) (paySites m xs) (paySites m ys) := by
  induction ht with
  | stay xs =>
    rw [show ((0 : Nat) : Rat) = 0 by rfl,Rat.zero_mul]
    exact Link.same _
  | @more k xs ys zs i forward hn hw h _ ih =>
    obtain ⟨f,rfl,hf'⟩ := h
    have hp (z : V d) (j : Fin d) :
        (xs.filter fun x => decide (id x = z ∧ i = j)).length ≤ 1 := by
      apply at_most_one hn
      intro x _ y _ hx hy
      exact (of_decide_eq_true hx).1.trans (of_decide_eq_true hy).1.symm
    have h₁ := unit_link xs id f (fun _ => i) forward hf' hp
      (fun _ hx _ hy => wrap_inj_near (hw _ hx) (hw _ hy)) hm hf hc
    rw [List.map_id] at h₁
    rw [Rat.natCast_add,show ((1 : Nat) : Rat) = 1 by rfl,Rat.add_mul,
      Rat.one_mul,Rat.add_comm]
    exact h₁.join (ih (by rwa [List.length_map]))

theorem travel_all (ht : ∀ x ∈ xs, ∃ k ≤ Q, Travel a N k (us.map (place x 1)) zs)
    (hm : 0 ≤ m) (hf : 0 < fee)
    (hc : (↑(1 : Nat) : Rat) * m * (us.length * m) ≤ B * fee * fee) :
    Link N B (xs.length * (Q * fee)) (paySites m (cloud xs us))
      (fun p => xs.length * paySites m zs p) := by
  induction xs with
  | nil =>
    simp only [cloud,List.flatMap_nil,List.length_nil,show ((0 : Nat) : Rat) = 0 by rfl,
      Rat.zero_mul]
    have he : paySites (d := d) m [] = fun _ => 0 := by
      funext p; simp [paySites,total,Rat.mul_zero]
    rw [he]
    exact Link.same _
  | cons x xs ih =>
    obtain ⟨k,hk,h⟩ := ht x (by simp)
    have h₁ := (travel_link h hm hf (by rwa [List.length_map])).mono
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk) (Rat.le_of_lt hf))
    have h₂ := ih (fun y hy => ht y (by simp [hy]))
    rw [List.length_cons,Rat.natCast_add,show ((1 : Nat) : Rat) = 1 by rfl,Rat.add_mul,
      Rat.one_mul,Rat.add_comm]
    apply (h₁.parallel h₂).adjust
    intro p
    simp only [cloud,List.flatMap_cons,paySites,total,List.map_append,List.sum_append]
    grind

theorem route_mass (hd : 1000000000 ≤ d) (b k : Nat) :
    (↑(routes d b k) : Rat) * unitMass d k = ↑(b * strength d * (2*d) : Nat) := by
  have h : 0 < ((↑((d-12)^k : Nat)) : Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by omega))
  have he : unitMass d k * ↑((d-12)^k : Nat) = ↑(strength d) :=
    Rat.div_mul_cancel (by grind)
  rw [routes,Rat.natCast_mul,Rat.natCast_mul b,Rat.natCast_mul (b * strength d),
    Rat.natCast_mul b]
  grind

theorem finish_cost {H : Nat} (hh : 0 < H) (hq : 0 < Q) :
    0 < endFee H Q ∧ H * (Q * endFee H Q) = 1/20 := by
  have ha := Rat.natCast_pos.mpr hh
  have hb := Rat.natCast_pos.mpr hq
  have h := Rat.mul_pos (Rat.mul_pos (show (0 : Rat) < 20 by decide) ha) hb
  have he : endFee H Q * (20 * H * Q) = 1 := Rat.div_mul_cancel (by grind)
  exact ⟨divpos' (by decide) h,by grind⟩

end Potts.FlowTest
