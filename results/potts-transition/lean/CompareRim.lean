import Amplify
import TransferCancel

/- Add the inner pins in the wired torus, then
   exchange interiors. The fixed rim radius n = 3m precedes N. -/
namespace Potts.FK
open Potts.Transfer
variable {d q m n N r : Nat} {s t : Odds}

private theorem pins_shift (a : V d) :
    @boxPins d q m a = pins ((rimKeys d m).map (shift a)) := by
  funext f
  simp [boxPins, pins, rimKeys, List.mem_map]
  exact ⟨fun h _ z hz hr he => he ▸ h z hz hr, fun h z hz hr => h _ z hz hr rfl⟩

private theorem pins_zero :
    @boxPins d q m (zero d) = pins (rimKeys d m) := by
  rw [pins_shift, show shift (zero d) = id from by funext z i; simp [shift, zero], List.map_id]

private theorem state_arm (x : V d) : @reachesState d q x r = arm x r := by
  funext f
  exact propext (reachesIffPath _ _)

theorem centre_lower (hq : 0 < q) (hr : r ≤ 3*m) (hn : m < N)
    (x : V d) (hball : ∀ z, dist x z ≤ r → interior m z) :
    hit d q s (3*m) * mass d q s N (pins (rimKeys d m)) ≤
    mass d q s (3*m) (wired (3*m)) *
      mass d q s N (fun f => pins (rimKeys d m) f ∧ arm x r f) := by
  let b := fun i => -x i
  have ha : boxFits m N (zero d) := by
    intro z hz i
    have := cubeBounds.mp hz i
    simp [shift, zero]
    omega
  have hb : boxFits m (3*m) b := by
    intro z hz i
    have := cubeBounds.mp hz i
    have hi := hball x (by simp [geometry_dist_self]) i
    unfold shift b
    omega
  let ps := (rimKeys d m).map (shift b)
  have h := interiorCancellation hq ha hb hball s
  rw [show shift (zero d) x = x from by funext i; simp [shift, zero],
      show shift b x = zero d from by funext i; simp [shift, b, zero]; omega,
      pins_zero, pins_shift, state_arm, state_arm] at h
  have hp : 0 < mass d q s (3*m) (fun f => wired (3*m) f ∧ pins ps f) := by
    have he : (fun f : State d q => wired (3*m) f ∧ pins ps f) =
        pins (rimKeys d (3*m) ++ ps) := by
      funext f
      rw [wired_pins]
      simp only [pins, List.forall_mem_append]
    rw [he]
    exact pins_pos hq _ _ _
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [Nat.mul_assoc (mass _ _ _ _ _), h, Nat.mul_right_comm, ← Nat.mul_assoc (mass d q s (3*m) (wired (3*m))), Nat.mul_right_comm
      (mass d q s (3*m) (wired (3*m)))]
  exact Nat.mul_le_mul_right _ (pinned_hit hq hr ps)

theorem rim_of_local (hd : 0 < d) (hq : 0 < q) (hst : s.u*t.v < t.u*s.v)
    (hsym : ∀ N r (x : V d), mass d q t N (arm x r) = q * mass d q t N (Cross (zero d) r))
    (hlo : ∀ r, ∃ D M : Nat, ∀ N ≥ M, mass d q t N (fun _ => True) ≤
       D * mass d q t N (arm (zero d) r)) : RimTransfer d q s t := by
  intro r
  obtain ⟨D,M,hD⟩ := hlo r
  obtain ⟨k,g,m,hk,hg,rfl,hlen⟩ := enoughCentres hd r ((s.u*t.v+1)*D*q)
  have hm : r < g*k := Nat.lt_of_lt_of_le (by omega : r < g)
    (Nat.le_mul_of_pos_right g hk)
  have hz : 0 < mass d q s (3*(g*k)) (wired (3*(g*k))) := by
    rw [wired_pins]
    exact pins_pos hq _ _ _
  refine ⟨3*(g*k), M+g*k+1,by omega,hz,fun N hn => ?_⟩
  have hb (x) (hx : x ∈ centres d k g) (z) (hz : dist x z ≤ r) : interior (g*k) z := by
    intro i
    have hi := centreBallInside (by omega : r < g) hx hz i
    omega
  have hlow := hD N (by omega)
  rw [hsym] at hlow
  have hu : q * mass d q t N (Cross (zero d) r) ≤ mass d q t N (fun _ => True) := by
    rw [← hsym N r (zero d)]
    exact eventBound (fun _ _ _ _ => trivial)
  rw [Nat.mul_assoc 2 q]
  apply amplify hq hz hst (rimKeys d (g*k)) (separatedCentres hg) _ hlen hlow hu
    (fun x _ => Nat.le_of_eq (hsym N r x)) (fun x hx => centre_lower hq (by omega)
      (by omega) x (hb x hx))
  intro x hx z hz
  apply cubeBounds.mpr
  intro i
  have := hb x hx z hz i
  omega

#print axioms rim_of_local
end Potts.FK
