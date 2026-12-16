import FlowBatch
import FlowCount

/- Uniform parameter choices for finite delivery. -/
namespace Potts.FlowTest
open Cut Network SliceFinite

def Delivery (d : Nat) : Prop :=
  ∀ {t : Odds} {n N Q r : Nat} {bs : List (V d)} {a o : V d},
    bs ≠ [] → bs.Pairwise (fun x y => 20 < dist x y) →
    (∀ x : V d, ∀ l : Nat, (bs.filter fun b => dist b x ≤ l).length ≤ d^2 + 2*l) →
    (∀ b ∈ bs, dist a b + 7 + 12*2^r ≤ N) →
    (∀ b ∈ bs, dist a b + 7 + (7 + dist b o) + d*(2*n+3)*2^r ≤ N) →
    (∀ b ∈ bs, 7 + dist b o + d*(2*n+3)*2^r ≤ Q) →
    (∀ i, -(N : Int) + n + 1 ≤ o i ∧ o i + (↑(2*n+3 : Nat) : Int)*↑(2^r : Nat) + n + 1 ≤ N) →
    0 < Q → 20*d*bs.length*Q ≤ (2^r)^3 →
    2*(t.u+t.v)^(bs.length*strength d*(2*d))*100000000 ≤ (2^r)^6 →
    ∀ {q : Nat} (j : Fin q), Test t n N bs j

private theorem choose_scale (d B C A : Nat) :
    ∃ r : Nat, 0 < 2^r ∧ 20*d*B*(C*2^r) ≤ (2^r)^3 ∧ A ≤ (2^r)^6 := by
  let r := max (20*d*B*C) A
  have hr : r ≤ 2^r := Nat.le_of_lt Nat.lt_two_pow_self
  have hs : 0 < 2^r := Nat.pow_pos (by decide)
  refine ⟨r, hs, ?_, Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hr)
    (Nat.le_pow (by decide))⟩
  rw [← Nat.mul_assoc]
  calc
    20*d*B*C*2^r ≤ 2^r*2^r :=
      Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_left _ _) hr)
    _ = (2^r)^2 := (Nat.pow_two _).symm
    _ ≤ (2^r)^3 := Nat.pow_le_pow_right hs (by decide)

private theorem clamp_origin {d n N w : Nat} {x : V d} (hx : x ∈ cube d N)
    (hw : w + n + 1 ≤ N) :
    ∃ o : V d, dist x o ≤ d*(w+n+1) ∧
      ∀ i, -(N : Int) + n + 1 ≤ o i ∧ o i + (w : Int) + n + 1 ≤ N := by
  let lo : Int := -(N : Int) + n + 1
  let hi : Int := (N : Int) - w - n - 1
  let o : V d := fun i => max lo (min hi (x i))
  have hlohi : lo ≤ hi := by omega
  have hcoord (i : Fin d) : lo ≤ o i ∧ o i ≤ hi :=
    ⟨Int.le_max_left _ _, Int.max_le.mpr ⟨hlohi, Int.min_le_left _ _⟩⟩
  refine ⟨o, ?_, fun i => ⟨(hcoord i).1, by have := (hcoord i).2; omega⟩⟩
  unfold dist
  have hsum := Pressure.sumMono (List.finRange d)
    (f := fun i => (x i - o i).natAbs) (g := fun _ => w+n+1) (by
      intro i _
      obtain ⟨hlo, hhi⟩ := Transfer.cubeBounds.mp hx i
      change (x i - max lo (min hi (x i))).natAbs ≤ w+n+1
      omega)
  simpa only [List.map_const', List.sum_replicate_nat, List.length_finRange] using hsum

theorem inputs_of_delivery {d q : Nat} (hd : 1000000000 ≤ d) (h : Delivery d) : Inputs d q := by
  constructor
  · intro t _ _ n _
    let A := 2*n+3
    let D := d*(A+n+1)
    let C := 7+D+d*A
    obtain ⟨r, hs, hwork, hmarks⟩ :=
      choose_scale d 1 C (2*(t.u+t.v)^(1*strength d*(2*d))*100000000)
    let s := 2^r
    change 0 < s at hs
    let w := A*s
    let Q := C*s
    let N := n+1+w+Q+7+12*s
    have hwidth : w+n+1 ≤ N := by omega
    have hQ : 0 < Q := Nat.mul_pos (by omega) hs
    have hQeq : Q = 7*s + D*s + d*w := by
      simp only [Q, C, w, Nat.add_mul, Nat.mul_assoc]
    have hD : d*(w+n+1) ≤ D*s := by
      unfold D
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      change A*s+n+1 ≤ (A+n+1)*s
      rw [Nat.add_mul (A+n) 1 s, Nat.add_mul A n s, Nat.one_mul]
      have := Nat.le_mul_of_pos_right n hs
      omega
    refine ⟨N, by omega, ?_⟩
    intro x hx j
    obtain ⟨o, hdist, ho⟩ := clamp_origin hx hwidth
    have htravel : 7 + dist x o + d*w ≤ Q := by
      have := Nat.le_mul_of_pos_right 7 hs
      omega
    refine h (t := t) (n := n) (N := N) (a := x) (o := o) (r := r) (Q := Q)
      (bs := [x]) (by simp) (by simp)
      ?_ ?_ ?_ ?_ ?_ hQ hwork hmarks j
    · intro y l
      have hf := List.length_filter_le (fun b => decide (dist b y ≤ l)) [x]
      have hd2 : 0 < d^2 := Nat.pow_pos (by omega)
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at hf
      omega
    · intro b hb
      have he := List.mem_singleton.mp hb
      subst b
      rw [geometry_dist_self]
      change 0 + 7 + 12*s ≤ N
      omega
    · intro b hb
      have he := List.mem_singleton.mp hb
      subst b
      rw [geometry_dist_self]
      change 0 + 7 + (7 + dist x o) + d*A*s ≤ N
      rw [Nat.mul_assoc]
      change 0 + 7 + (7 + dist x o) + d*w ≤ N
      omega
    · intro b hb
      have he := List.mem_singleton.mp hb
      subst b
      rw [Nat.mul_assoc]
      exact htravel
    · simpa only [w, Int.natCast_mul] using ho
  · intro t _ _ n _ k c
    let A := 2*n+3
    let B := d^2*2^k
    let D := R d k
    let C := 7+D+d*A
    obtain ⟨r, hs, hwork, hmarks⟩ :=
      choose_scale d B C (2*(t.u+t.v)^(B*strength d*(2*d))*100000000)
    let s := 2^r
    change 0 < s at hs
    let w := A*s
    let Q := C*s
    let N := c+n+1+w+Q+D+7+12*s
    have hQ : 0 < Q := Nat.mul_pos (by omega) hs
    have hQeq : Q = 7*s + D*s + d*w := by
      simp only [Q, C, w, Nat.add_mul, Nat.mul_assoc]
    refine ⟨N, by omega, by omega, ?_⟩
    intro xs bs hx hp j
    by_cases hb : bs = []
    · subst bs
      intro hne
      exact False.elim (hne rfl)
    have hbsize : bs.length ≤ B := pack_size hx hp
    have hnear (b : V d) (hb : b ∈ bs) : dist (zero d) b ≤ D := by
      obtain ⟨x, hxb, hdist⟩ := hp.2.1 b hb
      have hleaf := Describe.leavesRadius hx x hxb
      have htri := geometry_dist_triangle (zero d) x b
      change dist (zero d) x + d^2 ≤ D at hleaf
      omega
    have htravel (b : V d) (hb : b ∈ bs) : 7 + dist b (zero d) + d*w ≤ Q := by
      rw [Describe.distSymm b (zero d)]
      have := hnear b hb
      have := Nat.le_mul_of_pos_right 7 hs
      have := Nat.le_mul_of_pos_right D hs
      omega
    refine h (t := t) (n := n) (N := N) (a := zero d) (o := zero d) (r := r)
      (Q := Q) hb hp.1
      (local_count hx hp) ?_ ?_ ?_ ?_ hQ ?_ ?_ j
    · intro b hb
      change dist (zero d) b + 7 + 12*s ≤ N
      have := hnear b hb
      omega
    · intro b hb
      rw [Nat.mul_assoc]
      change dist (zero d) b + 7 + (7 + dist b (zero d)) + d*w ≤ N
      have := hnear b hb
      have := htravel b hb
      omega
    · intro b hb
      rw [Nat.mul_assoc]
      exact htravel b hb
    · intro i
      simp only [zero, ← Int.natCast_mul]
      change -(N : Int) + n + 1 ≤ 0 ∧ 0 + (w : Int) + n + 1 ≤ N
      omega
    · exact Nat.le_trans (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left _ hbsize)) hwork
    · have he : bs.length*strength d*(2*d) ≤ B*strength d*(2*d) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbsize)
      have hpow := Nat.pow_le_pow_right (Nat.add_pos_left t.hu t.v) he
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)) hmarks

end Potts.FlowTest
