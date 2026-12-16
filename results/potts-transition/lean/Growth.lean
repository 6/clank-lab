import World

/- The torus lower bound and an elementary
   growth contradiction in integer weights. -/
namespace Potts
variable {d q : Nat} {s t : Odds}

/-- A finite comparison between the s-wired rim ratio in one box and
    the t-periodic crossing ratio. Even when s is disordered, a fixed
    radius has positive free crossing probability. No uniformity in r. -/
def RimTransfer (d q : Nat) (s t : Odds) : Prop :=
  ∀ r : Nat, ∃ n M : Nat, 0 < n ∧ 0 < mass d q s n (wired n) ∧ ∀ N ≥ M,
    hit d q s n * mass d q t N (fun _ => True) ≤
    (2*q) * mass d q t N (Cross (zero d) r) * mass d q s n (wired n)

theorem orderedTransfer
    (hf : RimTransfer d q s t) (ho : Ordered d q s) :
    ∃ c : Nat, ∀ r : Nat, ∃ M : Nat, ∀ N ≥ M,
      mass d q t N (fun _ => True) ≤ c * mass d q t N (Cross (zero d) r) := by
  obtain ⟨k,hk⟩ := ho
  refine ⟨k*(2*q),fun r => ?_⟩
  obtain ⟨n,M,hn,hw,h⟩ := hf r
  refine ⟨M,fun N hN => ?_⟩
  apply Nat.le_of_mul_le_mul_left _ hw
  apply Nat.le_trans (Nat.mul_le_mul_right _ (hk n hn))
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left k (h N hN)) (Nat.le_of_eq (by ac_rfl))

/-- An integral form of Bernoulli's inequality without division. -/
theorem grow (a r : Nat) :
    (a+r)*a^r ≤ a*(a+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc a ((a+1)^r)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ih)
    rw [show a+r.succ = a+r+1 by omega, Nat.add_mul,
      Nat.one_mul, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    have h := Nat.mul_le_mul_right (a^r) (Nat.le_add_right a r)
    rw [Nat.mul_comm a (a^r)] at h
    exact Nat.add_le_add_left h _

theorem crossingThreshold (hq : 0 < q)
    (upper : ∀ r N, r < N →
      (t.u+t.v)^r * mass d q t N (Cross (zero d) r) ≤
        (2*d*t.u)^r * mass d q t N (fun _ => True))
    (lower : ∃ c : Nat, ∀ r : Nat, ∃ M : Nat, ∀ N ≥ M,
      mass d q t N (fun _ => True) ≤ c * mass d q t N (Cross (zero d) r)) :
    t.u+t.v ≤ 2*d*t.u := by
  obtain ⟨c,hc⟩ := lower
  let a := 2*d*t.u
  let r := (c+1)*a+1
  obtain ⟨M,hM⟩ := hc r
  let N := M+r+1
  have hu := upper r N (by unfold N; omega)
  have hl := hM N (by unfold N; omega)
  have hz := mass_pos (d := d) hq t N
  have h : (t.u+t.v)^r ≤ c*a^r := by
    apply Nat.le_of_mul_le_mul_right _ hz
    apply Nat.le_trans (Nat.mul_le_mul_left _ hl)
    rw [Nat.mul_left_comm, Nat.mul_assoc c]
    exact Nat.mul_le_mul_left _ hu
  apply Classical.byContradiction
  intro hn
  have ha : a+1 ≤ t.u+t.v := Nat.lt_of_not_ge hn
  have hp : 0 < a := by
    apply Classical.byContradiction
    intro he
    have h0 : a = 0 := by omega
    rw [h0, Nat.zero_pow (by unfold r; omega), Nat.mul_zero] at h
    have := Nat.pow_pos (n := r) (show 0 < t.u+t.v by have := t.hu; omega)
    omega
  have h' := Nat.le_trans (grow a r) (Nat.mul_le_mul_left a
    (Nat.le_trans (Nat.pow_le_pow_left ha r) h))
  rw [← Nat.mul_assoc a c, Nat.mul_comm a c] at h'
  have := Nat.le_of_mul_le_mul_right h' (Nat.pow_pos hp)
  unfold r at this
  rw [Nat.add_mul, Nat.one_mul] at this
  omega
end Potts
