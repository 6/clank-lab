import Deletion

/- The outstanding slicing statement only
   concerns finite spin weights, with no Branch or Sparse premise. -/
namespace Potts
variable {d q N : Nat} {t : Odds}

def localWeight (d : Nat) (t : Odds) (a : Nat) : Nat :=
  (t.u+t.v)^a * t.v^(2*d-a)

/-- One row per configuration of all other spins where colour zero
    passes H and the upper test. Other contributions to H go in extra. -/
inductive Sliced (d q : Nat) (t : Odds) : Nat → Nat → Prop where
  | empty (extra : Nat) : Sliced d q t 0 extra
  | add {X Y a : Nat} (tail : List Nat) (w : Nat) :
      Sliced d q t X Y → (a::tail).length = q → (a::tail).sum = 2*d →
      125*q*a ≤ 2*d*(125+q) →
      Sliced d q t (X+w*localWeight d t a)
        (Y+w*((a::tail).map (localWeight d t)).sum)

def SiteLaw (d q : Nat) (t : Odds) (N : Nat) : Prop :=
  ∀ (x : V d) (H : State d q → Prop), dist (zero d) x < N →
    (∀ f g : State d q, (f x).1.val = 0 →
      (∀ y, dist (zero d) y ≤ N → y ≠ x → (f y).1 = (g y).1) → H f → H g) →
    Sliced d q t
      (mass d q t N (fun f => ((f x).1.val = 0 ∧ ¬ Exceptional x f) ∧ H f))
      (mass d q t N H)

private theorem prodScaled (d : Nat) (t : Odds) (ns : List Nat) (h : ns.sum ≤ 2*d) :
    (ns.map (localWeight d t)).prod * t.v^ns.sum =
      (t.u+t.v)^ns.sum * (t.v^(2*d))^ns.length := by
  induction ns with
  | nil => simp
  | cons a ns ih =>
    rw [List.sum_cons] at h
    specialize ih (by omega)
    have eq : localWeight d t a * t.v^a = (t.u+t.v)^a * t.v^(2*d) := by
      unfold localWeight
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons,
        Nat.pow_add, Nat.pow_add, Nat.pow_succ]
    calc
      _ = (localWeight d t a * t.v^a) *
          ((ns.map (localWeight d t)).prod * t.v^ns.sum) := by ac_rfl
      _ = _ := by rw [eq, ih]; ac_rfl

theorem rowProduct (hq : 3 ≤ q) (ns : List Nat) (hl : ns.length = q) (hs : ns.sum = 2*d) :
    (ns.map (localWeight d t)).prod = ((t.u+t.v)*t.v^(q-1))^(2*d) := by
  have he := prodScaled d t ns (by omega)
  rw [hs, hl, Nat.pow_right_comm t.v, show q = q-1+1 by omega, Nat.pow_succ t.v (q-1)] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := 2*d) t.hv)
  rw [he, Nat.mul_pow (t.v^(q-1)), Nat.mul_pow (t.u+t.v), Nat.mul_assoc]

theorem slicedBound (hq : 3 ≤ q)
    (hm : ∀ xs : List Nat, xs.length^xs.length * xs.prod ≤ xs.sum^xs.length)
    (hs : ∀ {a S P : Nat}, a ≤ 2*d → 125*q*a ≤ 2*d*(125+q) →
      P = ((t.u+t.v)*t.v^(q-1))^(2*d) → q^q * P ≤ S^q →
      100*2*d*t.u * ((t.u+t.v)^a * t.v^(2*d-a)) ≤ 99*(t.u+t.v) * S)
    (h : SiteLaw d q t N) : SiteBound d q t N := by
  intro x H hx hH
  suffices hh : ∀ X Y, Sliced d q t X Y → 100*2*d*t.u * X ≤ 99*(t.u+t.v) * Y from
    hh _ _ (h x H hx hH)
  intro X Y hxy
  induction hxy with
  | empty => simp
  | @add X Y a ns w _ hl he ha ih =>
    have hmean := hm ((a::ns).map (localWeight d t))
    rw [List.length_map, hl] at hmean
    have hrow := hs (by rw [List.sum_cons] at he; omega) ha (rowProduct hq _ hl he) hmean
    rw [Nat.mul_add, Nat.mul_add]
    apply Nat.add_le_add ih
    rw [Nat.mul_left_comm, Nat.mul_left_comm (99*_)]
    exact Nat.mul_le_mul_left _ hrow
end Potts
