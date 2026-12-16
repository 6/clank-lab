import Geometry

namespace Potts

variable {d q N k : Nat} {t : Odds}

def Tests (ss bs : List (V d)) (f : State d q) : Prop :=
  (∀ x ∈ ss, (f x).1.val = 0 ∧ ¬ Exceptional x f) ∧ ∀ b ∈ bs, Exceptional b f

def SiteBound (d q : Nat) (t : Odds) (N : Nat) : Prop :=
  ∀ (x : V d) (H : State d q → Prop),
    dist (zero d) x < N →
    (∀ f g : State d q, (f x).1.val = 0 →
      (∀ y, dist (zero d) y ≤ N → y ≠ x → (f y).1 = (g y).1) → H f → H g) →
    (100*2*d*t.u) *
      mass d q t N (fun f => ((f x).1.val = 0 ∧ ¬ Exceptional x f) ∧ H f) ≤
    (99*(t.u+t.v)) * mass d q t N H

private def deletionNeighbours (a : V d) : List (V d) :=
  (List.finRange d).flatMap fun i => [step a i 1, step a i (-1)]

private theorem deletion_neighbour_dist {a y : V d}
    (hy : y ∈ deletionNeighbours a) (z : V d) :
    dist z y ≤ dist z a + 1 := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · simpa using geometry_dist_step z a i 1
  · simpa using geometry_dist_step z a i (-1)

private theorem deletion_exception_mono {a : V d} {f g : State d q}
    (hzero : ∀ y ∈ deletionNeighbours a, (f y).1.val = 0 → (g y).1.val = 0)
    (hf : Exceptional a f) : Exceptional a g := by
  have hcount :
      ((deletionNeighbours a).filter fun y => (f y).1.val == 0).length ≤
        ((deletionNeighbours a).filter fun y => (g y).1.val == 0).length := by
    simp only [← List.countP_eq_length_filter]
    apply List.countP_mono_left
    simpa using hzero
  exact Nat.lt_of_lt_of_le hf (Nat.mul_le_mul_left (125*q) hcount)

private theorem deletion_tests_transfer {x : V d} {ss bs : List (V d)}
    (hx : x ∉ ss) (ha : ∀ a ∈ ss, dist (zero d) a < N)
    (hb : ∀ b ∈ bs, dist (zero d) b < N)
    (hfar : ∀ b ∈ bs, 20 < dist b x)
    (f g : State d q) (hzero : (f x).1.val = 0)
    (heq : ∀ y, dist (zero d) y ≤ N → y ≠ x → (f y).1 = (g y).1)
    (hf : Tests ss bs f) : Tests ss bs g := by
  constructor
  · intro a hmem
    have hax : a ≠ x := fun h => hx (h ▸ hmem)
    refine ⟨?_, fun hg => (hf.1 a hmem).2 (deletion_exception_mono ?_ hg)⟩
    · rw [← heq a (Nat.le_of_lt (ha a hmem)) hax]
      exact (hf.1 a hmem).1
    · intro y hy hyzero
      by_cases hyx : y = x
      · simpa only [hyx] using hzero
      · have hyN := Nat.le_trans (deletion_neighbour_dist hy (zero d)) (ha a hmem)
        rw [heq y hyN hyx]
        exact hyzero
  · intro b hmem
    apply deletion_exception_mono _ (hf.2 b hmem)
    intro y hy hyzero
    have hyx : y ≠ x := by
      intro he
      subst y
      have hnear := deletion_neighbour_dist hy b
      have hself := geometry_dist_self b
      have hsep := hfar b hmem
      omega
    have hyN := Nat.le_trans (deletion_neighbour_dist hy (zero d)) (hb b hmem)
    rw [← heq y hyN hyx]
    exact hyzero

/- Only one specific pack occurs in the deletion. -/
theorem deleteTestsAt {D M : Nat} (hc : SiteBound d q t N)
    {ss bs : List (V d)}
    (hn : ss.Nodup) (ha : ∀ x ∈ ss, dist (zero d) x < N)
    (hb : ∀ b ∈ bs, dist (zero d) b < N)
    (hfar : ∀ x ∈ ss, ∀ b ∈ bs, 20 < dist b x)
    (hs : D^bs.length * mass d q t N (fun f => ∀ b ∈ bs, Exceptional b f) ≤
      M) :
    (100*2*d*t.u)^ss.length * D^bs.length * mass d q t N (Tests ss bs) ≤
      (99*(t.u+t.v))^ss.length * M := by
  let A := 100*2*d*t.u
  let B := 99*(t.u+t.v)
  let P := D^bs.length
  change A^ss.length * P * mass d q t N (Tests ss bs) ≤
    B^ss.length * M
  induction ss with
  | nil =>
    have hevents : Tests [] bs = (fun f : State d q => ∀ b ∈ bs, Exceptional b f) := by
      funext f
      apply propext
      simp [Tests]
    simpa [hevents, P] using hs
  | cons x ss ih =>
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hn
    have hhead : x ∈ x :: ss := List.mem_cons_self
    have haTail : ∀ a ∈ ss, dist (zero d) a < N :=
      fun a hm => ha a (List.mem_cons_of_mem _ hm)
    have hfarTail : ∀ a ∈ ss, ∀ b ∈ bs, 20 < dist b a :=
      fun a hm => hfar a (List.mem_cons_of_mem _ hm)
    have htail := ih hnodup haTail hfarTail
    have hstep := hc x (Tests ss bs) (ha x hhead)
      (deletion_tests_transfer hnot haTail hb (hfar x hhead))
    have hevents :
        (fun f : State d q => ((f x).1.val = 0 ∧ ¬ Exceptional x f) ∧ Tests ss bs f) =
          Tests (x :: ss) bs := by
      funext f
      apply propext
      simp only [Tests, List.forall_mem_cons, and_assoc]
    rw [hevents] at hstep
    simp only [List.length_cons, Nat.pow_succ]
    calc
      _ = (A^ss.length * P) * (A * mass d q t N (Tests (x :: ss) bs)) := by ac_rfl
      _ ≤ (A^ss.length * P) * (B * mass d q t N (Tests ss bs)) :=
        Nat.mul_le_mul_left _ hstep
      _ = B * (A^ss.length * P * mass d q t N (Tests ss bs)) := by ac_rfl
      _ ≤ B * (B^ss.length * M) :=
        Nat.mul_le_mul_left _ htail
      _ = _ := by ac_rfl


theorem deleteTests (hc : SiteBound d q t N) (hs : Sparse d q t k N)
    {xs ss bs : List (V d)} (hx : Leaves (zero d) k xs) (hp : Pack xs bs)
    (hn : ss.Nodup) (ha : ∀ x ∈ ss, dist (zero d) x < N)
    (hb : ∀ b ∈ bs, dist (zero d) b < N)
    (hfar : ∀ x ∈ ss, ∀ b ∈ bs, 20 < dist b x) :
    (100*2*d*t.u)^ss.length * (2^(d/125000))^bs.length * mass d q t N (Tests ss bs) ≤
      (99*(t.u+t.v))^ss.length * mass d q t N (fun _ => True) :=
  deleteTestsAt hc hn ha hb hfar (hs xs bs hx hp)
end Potts
