import MoveStart

/- The same translation on every history preserves the fibre bound, even at the seam. -/
namespace Potts.FlowTest
open Cut Network SliceFinite
open scoped Classical
variable {d N Q s k : Nat}

variable {a : V d} {bs us vs : List (V d)}
noncomputable section

def cloud (xs us : List (V d)) := xs.flatMap fun x => us.map (place x 1)

def filled (bs us : List (V d)) :=
  paySites (unitMass d 6 / ↑us.length) (cloud (bases bs 6) us)

def Thin (bs : List (V d)) :=
  ∀ z : V d, ∀ l : Nat, (bs.filter fun b => dist b z ≤ l).length ≤ d^2+2*l

theorem cloud_close {x b u : V d} (hx : x ∈ hist b 6) (hu : dist (zero d) u ≤ 12*s) :
    dist b (place x 1 u) ≤ 7 + 12*s := by
  have he : dist x (place x 1 u) = dist (zero d) u := by
    rw [← shifted_dist]
    simp [place]
    congr 1; funext i; omega
  exact Nat.le_trans (geometry_dist_triangle b x _) (Nat.add_le_add
    (hist_dist (by decide) hx) (he ▸ hu : dist x (place x 1 u) ≤ 12*s))

theorem cloud_count (hc : Thin bs) (hn : us.Nodup)
    (hw : ∀ u ∈ us, (∀ j : Fin d, 6 ≤ j.val → u j = 0) ∧ dist (zero d) u ≤ 12*s)
    (p : V d → Bool) (z : V d) (hp : ∀ x, p x → x = z) :
    ((cloud (bases bs 6) us).filter p).length ≤ (d^2+2*(14+12*s))*8640 := by
  rw [cloud,bases,List.flatMap_assoc]
  refine Nat.le_trans (block_bound (P := 8640) (q := fun b => dist b z ≤ 14+12*s) ?_ ?_)
    (Nat.mul_le_mul_right _ (hc z _))
  · intro b _
    refine Nat.le_trans (block_bound (P := 1)
      (q := fun x => @decide (∀ j : Fin d, 6 ≤ j.val → x j = z j) (Classical.propDecidable _))
      ?_ ?_) ?_
    · intro x _
      rw [List.filter_map,List.length_map]
      apply at_most_one hn
      intro u _ v _ hu hv
      have h := (hp (place x 1 u) hu).trans (hp (place x 1 v) hv).symm
      funext j
      simpa [place] using congrFun h j
    · intro x _ y hy h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
      refine @decide_eq_true _ (Classical.propDecidable _) ?_
      intro j hj
      rw [← hp _ h]
      simp [place,(hw u hu).1 j hj]
    · rw [Nat.mul_one]
      exact hist_projection_count b z
  · intro b _ y hy h
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    apply decide_eq_true
    rw [← hp _ h]
    have := cloud_close hx (hw u hu).2
    omega

private theorem revert_step (x : V d) (i : Fin d) (t : Int) :
    step (step x i t) i (-t) = x := by
  funext j
  by_cases h : i = j <;> simp [step,h] <;> omega

theorem translate_half (hd : 1000000000 ≤ d) (hs : 0 < s) (hc : Thin bs)
    (ha : ∀ b ∈ bs, dist a b + 7 + 12*s ≤ N)
    (hn : us.Nodup) (hl : s^6 ≤ us.length)
    (hw : ∀ u ∈ us, (∀ j : Fin d, 6 ≤ j.val → u j = 0) ∧ dist (zero d) u ≤ 12*s)
    (i : Fin d) (t : Nat) :
    let xs := cloud (bases bs 6) us
    let m := unitMass d 6 / ↑us.length / 2
    Link N (energy d bs.length) (t * growFee s)
      (paySites m xs) (paySites m (xs.map fun x => step x i t)) := by
  intro xs m
  have hw' (x : V d) (hx : x ∈ xs) : dist a x ≤ N := by
    obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have := geometry_dist_triangle a b (place y 1 u)
    have := ha b hb
    have := cloud_close hy (hw u hu).2
    omega
  induction t with
  | zero =>
    have hz : (fun x : V d => step x i ↑(0 : Nat)) = id := by
      funext x j
      simp [step]
    rw [hz,List.map_id,show ((0 : Nat) : Rat) = 0 by rfl,Rat.zero_mul]
    exact Link.same _
  | succ t ih =>
    rw [Rat.natCast_add,show ((1 : Nat) : Rat) = 1 by rfl,Rat.add_mul,Rat.one_mul]
    apply ih.join
    have hl' : xs.length = routes d bs.length 6 * us.length := by
      unfold xs; rw [cloud,flat_length (l := us.length) (by simp),
        bases_length hd (by decide)]
    have hp : 0 < (s : Rat) := Rat.natCast_pos.mpr hs
    have hf : 0 < growFee s := divpos' (by decide) (Rat.mul_pos
      (Rat.mul_pos (by decide) hp) hp)
    have hm : 0 ≤ m := divnn (divnn (unit_nn hd 6) (Rat.natCast_pos.mpr
      (Nat.lt_of_lt_of_le (Nat.pow_pos hs) hl))) (by decide)
    refine unit_link (P := (d^2+2*(14+12*s))*8640) xs (fun x => step x i t) (fun x => step x i ↑(t+1 : Nat))
      (fun _ => i) true ?_ ?_ ?_ hm hf (by rw [hl']; exact fee_grow hd hs hl)
    · intro x _
      right
      funext j
      by_cases h : i = j <;> simp [step,h,Int.add_assoc]
    · intro z j
      apply cloud_count hc hn hw _ (step z i (-(t : Int)))
      intro x hx
      rw [← (of_decide_eq_true hx).1,revert_step]
    · intro x hx y hy h
      have he := Transfer.wrapStepCongr h i (-(t : Int))
      rw [revert_step,revert_step] at he
      rw [wrap_inj_near (hw' x hx) (hw' y hy) he]

private theorem cloud_double (xs us : List (V d)) (i : Fin d) (s : Nat) (p : V d → Rat) :
    total (cloud xs (us ++ us.map (fun x => step x i s))) p =
    total (cloud xs us) p + total ((cloud xs us).map (fun x => step x i s)) p := by
  have he (x u : V d) : place x 1 (step u i s) = step (place x 1 u) i s := by
    funext j
    by_cases h : i = j <;> simp [place,step,h,Int.add_assoc]
  unfold cloud
  rw [List.map_flatMap,sum_blocks,sum_blocks,sum_blocks,add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp [total,Function.comp_def,he]

theorem doubling (hd : 1000000000 ≤ d) (hs : 0 < s) (hc : Thin bs)
    (ha : ∀ b ∈ bs, dist a b + 7 + 12*s ≤ N)
    (hg : Grow s k us vs) :
    Link N (energy d bs.length) (k * (s * growFee s)) (filled bs us) (filled bs vs) := by
  induction hg with
  | stay xs =>
    simp only [show ((0 : Nat) : Rat) = 0 by rfl,Rat.zero_mul]
    exact Link.same _
  | @more k xs ys i _ hn hl hw _ ih =>
    rw [Rat.natCast_add,Rat.add_mul,show ((1 : Nat) : Rat) = 1 by rfl,
      Rat.one_mul,Rat.add_comm]
    apply Link.join _ ih
    apply (translate_half hd hs hc ha hn hl hw i s).adjust
    intro p
    have hh : 0 < (xs.length : Rat) :=
      Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (Nat.pow_pos hs) hl)
    have he : unitMass d 6 / (↑xs.length + ↑xs.length) = unitMass d 6 / ↑xs.length / 2 := by
      have hx := Rat.div_mul_cancel (a := unitMass d 6) (show (xs.length : Rat) ≠ 0 by grind)
      have hy := Rat.div_mul_cancel (a := unitMass d 6 / ↑xs.length) (by decide : (2 : Rat) ≠ 0)
      have hz := Rat.div_mul_cancel (a := unitMass d 6)
        (show (xs.length : Rat) + ↑xs.length ≠ 0 by grind)
      have := Rat.mul_inv_cancel (xs.length : Rat) (by grind)
      grind
    unfold filled paySites
    rw [List.length_append,List.length_map,Rat.natCast_add,he,cloud_double]
    have := Rat.div_mul_cancel (a := unitMass d 6 / ↑xs.length) (by decide : (2 : Rat) ≠ 0)
    grind

def reserveFee (s : Nat) : Rat := 6 / (100 * (s : Rat))

theorem grow_sum (hs : 0 < s) :
    reserveFee s = 6*(s * growFee s) + reserveFee (2*s) := by
  have hp : 0 < (s : Rat) := Rat.natCast_pos.mpr hs
  have h₁ : reserveFee s * (100 * (s : Rat)) = 6 :=
    Rat.div_mul_cancel (by grind)
  have h₂ : reserveFee (2*s) * (100 * (↑(2*s : Nat) : Rat)) = 6 :=
    Rat.div_mul_cancel (by rw [Rat.natCast_mul]; grind)
  have h₃ : growFee s * (200 * (s : Rat) * s) = 1 :=
    Rat.div_mul_cancel (by have := Rat.mul_pos hp hp; grind)
  rw [Rat.natCast_mul] at h₂
  have := Rat.mul_inv_cancel (s : Rat) (by grind)
  grind

#print axioms doubling
end
end Potts.FlowTest
