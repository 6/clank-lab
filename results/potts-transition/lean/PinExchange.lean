import Pin
import TransferCancel

namespace Potts.FK
open Potts.Transfer

variable {d q N n : Nat}

private theorem exchangeCentre {a b : V d} {f g : State d q}
    (hn : 0 < n) (ha : boxFitsWeak n N a) :
    (exchange n N a b f g a).1 = (g b).1 := by
  have hzero : interior n (zero d) := fun _ => hn
  have hshift (c : V d) : shift c (zero d) = c := by
    funext i
    simp [shift, zero]
  have hat := exchangeAt (m := n) (b := b) (f := f) (g := g)
    (boxFitsWeakMem ha (interiorMem hzero))
  simpa only [hshift, hzero, ite_true] using congrArg Prod.fst hat

theorem pins_exchange (hq : 0 < q) (hn : 0 < n) (t : Odds) (a : V d)
    (ha : boxFits n N a) (ps : List (V d))
    (hout : ∀ x ∈ ps, ¬ interior n (unshift a (wrap N x)))
    (hr : ∀ z ∈ cube d n, rim n z → shift a z ∈ ps) :
    mass d q t N (pins (a::ps)) * mass d q t n (wired n) =
    mass d q t N (pins ps) * mass d q t n (fun f => wired n f ∧ (f (zero d)).1.val = 0) := by
  have hb : boxFitsWeak n n (zero d) := by
    intro z hz i
    have hi := cubeBounds.mp hz i
    simp only [shift, zero, Int.zero_add]
    omega
  have hcons : @pins d q (a::ps) = (fun f => pins ps f ∧ (f a).1.val = 0) := by
    funext f
    simp only [pins, List.forall_mem_cons, and_comm]
  rw [hcons]
  refine exchangeCancellation hq ha.weak hb t ?_ ?_ ?_ ?_ ?_ ?_
  · intro f g hperiodic hf x hx
    rw [exchangeSpinOutside (hout x hx) hperiodic]
    exact hf x hx
  · intro f g _ hg
    exact exchangeWire hb hg
  · intro f hf z hz hzr
    exact hf _ (hr z hz hzr)
  · intro g hg z hz hzr
    have hzshift : shift (zero d) z = z := by
      funext i
      simp [shift, zero]
    simpa only [hzshift] using hg z hz hzr
  · intro f g
    rw [exchangeCentre hn ha.weak]
  · intro f g
    rw [exchangeCentre hn hb]

#print axioms pins_exchange

end Potts.FK
