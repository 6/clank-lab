import Splice

/-! Absorption in the concrete lift. Iterating down by two from any
common radius avoids choosing a solution of maximum depth. -/
namespace Triad.Affine
variable {V M H : Type} {n : Nat} {E : V → V → Prop} {D : Domain V M}
  {W : Marks D n} {S : MapN V n → Prop} {o : Op V}

namespace Marks.Lifted
variable (L : W.Lifted E S) (d : D.Divisor (Poly E)) (ho : Poly E o) (w : Special o)
include L d ho

theorem exceptional (w : Special o) {s t} (hs : S s) (ht : S t) :
    S (fun v => w.trace (s v) (t v)) ∧
    W.label (fun v => w.trace (s v) (t v)) = W.label t := by
  obtain ⟨F⟩ := d.linear o ho
  have a := W.sum d s (L.solution _ hs)
  have b := W.sum d t (L.solution _ ht)
  refine ⟨?_,Prod.ext (F.second w a.1 b.1) (F.second w a.2.1 b.2.1)⟩
  let j : Fin o.n := ⟨0,o.pos⟩
  have mem (i) : S (pulse j s t i) := by unfold pulse; split <;> assumption
  have e : (fun v => w.trace (s v) (t v)) = compose o (pulse j s t) := by
    funext v
    rw [← w.wnu _ _ j]
    apply congrArg o.f
    funext i
    unfold pulse
    split <;> rfl
  exact e.symm ▸ L.closed o ho _ mem

include w

/-- The oneDepth argument on a sequence of closed balls. If s is in
the small ball and all solutions lie in the next larger one, every
label is supplied in the small ball by the special trace with s. -/
theorem shrinkBall (U : Nat → MapN V n → Prop)
    (closed : ∀ r, Sub E (fun t => S t ∧ U r t))
    (absorb : ∀ r s t, S s → S t → U r s → U (r+2) t → U r (fun v => w.trace (s v) (t v)))
    (r : Nat) {s} (hs : S s) (inside : U r s)
    (bound : ∀ t, S t → U (r+2) t) : ∀ t, S t → U r t := by
  have full : W.Full (fun t => S t ∧ U r t) := by
    intro p
    obtain ⟨t,ht,e⟩ := L.onto p
    obtain ⟨h,f⟩ := L.exceptional d ho w hs ht
    exact ⟨_,⟨h,absorb _ s t hs ht inside (bound t ht)⟩,f.trans e⟩
  exact fun t ht => (L.minimal _ (closed r) full (fun _ h => h.1) t ht).2

theorem allBalls (U : Nat → MapN V n → Prop)
    (closed : ∀ r, Sub E (fun t => S t ∧ U r t))
    (absorb : ∀ r s t, S s → S t → U r s → U (r+2) t → U r (fun v => w.trace (s v) (t v)))
    (pad : ∀ r s, S s → U r s → U (r+2) s)
    (r k : Nat) {s} (hs : S s) (inside : U r s)
    (bound : ∀ t, S t → U (r+2*k) t) : ∀ t, S t → U r t := by
  induction k generalizing r with
  | zero => exact bound
  | succ k ih =>
    apply L.shrinkBall d ho w U closed absorb r hs inside
    apply ih (r+2) (pad r s hs inside)
    rw [show r+2+2*k = r+2*(k+1) by omega]
    exact bound

theorem oneDepth (U : Nat → MapN V n → Prop) (depth : MapN V n → Nat)
    (closed : ∀ r, Sub E (fun t => S t ∧ U r t))
    (absorb : ∀ r s t, S s → S t → U r s → U (r+2) t → U r (fun v => w.trace (s v) (t v)))
    (pad : ∀ r s, S s → U r s → U (r+2) s)
    (least : ∀ s, S s → U (depth s) s ∧ ∀ r, U r s → depth s ≤ r)
    (bound : ∀ s, S s → ∃ k, ∀ t, S t → U (depth s + 2*k) t) :
    ∀ s t, S s → S t → depth s = depth t := by
  have le (s t) (hs : S s) (ht : S t) : depth t ≤ depth s := by
    obtain ⟨k,b⟩ := bound s hs
    exact (least t ht).2 _ (L.allBalls d ho w U closed absorb pad _ k hs (least s hs).1 b t ht)
  exact fun s t hs ht => Nat.le_antisymm (le t s ht hs) (le s t hs ht)

#print axioms exceptional
#print axioms oneDepth
end Marks.Lifted
end Triad.Affine
