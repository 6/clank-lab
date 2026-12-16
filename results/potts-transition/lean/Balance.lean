import Budget

/- Find the exact worst conditional row using a
   supporting line at two consecutive integer neighbour counts. -/
namespace Potts
variable {d q : Nat} {t : Odds}

def topCount (d q : Nat) := min (2*d) (2*d*(125+q)/(125*q))

def balancedTail (n k : Nat) : List Nat :=
  List.replicate (n%k) (n/k+1) ++ List.replicate (k-n%k) (n/k)

def WorstRow (d q : Nat) (t : Odds) : Prop :=
  let A := topCount d q
  100*2*d*t.u * localWeight d t A ≤
    99*(t.u+t.v) * (((A :: balancedTail (2*d-A) (q-1)).map (localWeight d t)).sum)

private theorem stepW (a : Nat) (ha : a < 2*d) :
    t.v * localWeight d t (a+1) = t.v * localWeight d t a + t.u * localWeight d t a := by
  unfold localWeight
  rw [← Nat.add_mul, Nat.add_comm t.v t.u, Nat.pow_succ,
    show 2*d-a = 2*d-(a+1)+1 by omega, Nat.pow_succ t.v]
  ac_rfl

private theorem monoW {a b : Nat} (h : a ≤ b) (hb : b ≤ 2*d) :
    localWeight d t a ≤ localWeight d t b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step b _ ih =>
    apply Nat.le_trans (ih (by omega))
    apply Nat.le_of_mul_le_mul_left _ t.hv
    rw [stepW b hb]
    omega

private theorem deltaW (t : Odds) (a : Nat) (ha : a < 2*d) :
    t.v * (localWeight d t (a+1) - localWeight d t a) = t.u * localWeight d t a := by
  rw [Nat.mul_sub, stepW a ha]; omega

private theorem monoDelta {a b : Nat} (h : a ≤ b) (hb : b < 2*d) :
    localWeight d t (a+1) - localWeight d t a ≤
      localWeight d t (b+1) - localWeight d t b := by
  apply Nat.le_of_mul_le_mul_left _ t.hv
  rw [deltaW t a (by omega : a < 2*d), deltaW t b hb]
  exact Nat.mul_le_mul_left _ (monoW h (by omega))

private theorem supportW {a r : Nat} (ha : a ≤ 2*d) (hr : r < 2*d) :
    let W := localWeight d t
    let δ := W (r+1) - W r
    W r + a*δ ≤ W a + r*δ := by
  dsimp only
  rcases Nat.le_total r a with h | h
  · induction h with
    | refl => exact Nat.le_refl _
    | @step a h ih =>
      have hh := monoDelta (t := t) h (by omega : a < 2*d)
      have := ih (by omega)
      rw [Nat.succ_mul]
      rw [Nat.succ_eq_add_one]
      have := monoW (t := t) (by omega : a ≤ a+1) (by omega : a+1 ≤ 2*d)
      omega
  · let δ := localWeight d t (r+1) - localWeight d t r
    suffices ∀ b, a ≤ b → b ≤ r →
        localWeight d t b + a*δ ≤ localWeight d t a + b*δ from this r h (by omega)
    intro b hab hbr
    induction hab with
    | refl => exact Nat.le_refl _
    | @step b h ih =>
      have hh := monoDelta (t := t) (by omega : b ≤ r) hr
      have := ih (by omega)
      rw [Nat.succ_mul]
      unfold δ at *
      rw [Nat.succ_eq_add_one]
      omega

private theorem supportSum {ns : List Nat} {r : Nat} (hs : ns.sum ≤ 2*d) (hr : r < 2*d) :
    let W := localWeight d t
    let δ := W (r+1) - W r
    ns.length*W r + ns.sum*δ ≤ (ns.map W).sum + ns.length*(r*δ) := by
  dsimp only
  induction ns with
  | nil => simp
  | cons a ns ih =>
    rw [List.sum_cons] at hs
    have h := supportW (t := t) (by omega : a ≤ 2*d) hr
    dsimp only at h
    have := ih (by omega)
    rw [List.length_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mul a ns.sum,
      Nat.succ_mul, Nat.succ_mul]
    omega

private theorem balancedSize {k n : Nat} (hk : 0 < k) :
    (balancedTail n k).length = k ∧ (balancedTail n k).sum = n := by
  have h := Nat.mod_lt n hk
  simp only [balancedTail, List.length_append, List.length_replicate, List.sum_append,
    List.sum_replicate_nat, Nat.mul_add, Nat.mul_one, Nat.sub_mul]
  have := Nat.div_add_mod n k
  have := Nat.mul_le_mul_right (n/k) (Nat.le_of_lt h)
  omega

private theorem balancedMin {n k : Nat} {ns : List Nat} (hk : 2 ≤ k) (hd : 0 < d)
    (hl : ns.length = k) (hn : n ≤ ns.sum) (hs : ns.sum ≤ 2*d) :
    ((balancedTail n k).map (localWeight d t)).sum ≤ (ns.map (localWeight d t)).sum := by
  have hr : n/k < 2*d := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.lt_of_le_of_lt (by omega : n ≤ 2*d) (by
      have := Nat.mul_le_mul_left (2*d) hk
      omega))
  have h := supportSum (t := t) hs hr
  dsimp only at h
  rw [hl, ← Nat.mul_assoc k (n/k)] at h
  have hlo := Nat.mul_le_mul_right (localWeight d t (n/k+1) - localWeight d t (n/k)) hn
  have hh := Nat.add_le_add_left hlo (k * localWeight d t (n/k))
  have hu := Nat.le_trans hh h
  have hsplit := congrArg (fun i => i * (localWeight d t (n/k+1) - localWeight d t (n/k))) (Nat.div_add_mod n k)
  rw [Nat.add_mul] at hsplit
  simp only [balancedTail, List.map_append, List.map_replicate, List.sum_append,
    List.sum_replicate_nat, Nat.sub_mul]
  have := Nat.mul_le_mul_right (localWeight d t (n/k)) (Nat.le_of_lt (Nat.mod_lt n (by omega : 0 < k)))
  have he := Nat.mul_sub (n%k) (localWeight d t (n/k+1)) (localWeight d t (n/k))
  omega

theorem row_iff_worst (hd : 0 < d) (hq : 3 ≤ q) :
    RowBound d q t ↔ WorstRow d q t := by
  let A := topCount d q
  have hA : A ≤ 2*d := Nat.min_le_left _ _
  have hp : 0 < 125*q := by omega
  constructor
  · intro h
    have ⟨hl,he⟩ := balancedSize (n := 2*d-A) (by omega : 0 < q-1)
    apply h A (balancedTail (2*d-A) (q-1))
    · rw [List.length_cons, hl]; omega
    · rw [List.sum_cons, he]; omega
    · rw [Nat.mul_comm (125*q)]
      exact (Nat.le_div_iff_mul_le hp).mp (Nat.min_le_right _ _)
  · intro h a ns hl he ha
    rw [List.length_cons] at hl
    rw [List.sum_cons] at he
    rw [Nat.mul_comm (125*q)] at ha
    have hle : a ≤ A := Nat.le_min.mpr ⟨by omega, (Nat.le_div_iff_mul_le hp).mpr ha⟩
    have h₁ := monoW (t := t) hle hA
    have h₂ := balancedMin (t := t) (by omega : 2 ≤ q-1) hd
      (by omega : ns.length = q-1) (by omega : 2*d-A ≤ ns.sum) (by omega)
    change 100*2*d*t.u * localWeight d t A ≤ 99*(t.u+t.v) *
      ((A :: balancedTail (2*d-A) (q-1)).map (localWeight d t)).sum at h
    rw [List.map_cons, List.sum_cons, Nat.mul_add] at h ⊢
    rcases Nat.le_total (100*2*d*t.u) (99*(t.u+t.v)) with ht | ht
    · exact Nat.le_trans (Nat.mul_le_mul_right _ ht) (Nat.le_add_right _ _)
    · have hx := Nat.mul_le_mul_left (100*2*d*t.u - 99*(t.u+t.v)) h₁
      rw [Nat.sub_mul, Nat.sub_mul] at hx
      have := Nat.mul_le_mul_left (99*(t.u+t.v)) h₂
      omega

#print axioms row_iff_worst
end Potts
