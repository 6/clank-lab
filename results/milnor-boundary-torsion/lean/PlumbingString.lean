import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Integral arithmetic for the signed plumbing strings of Sugawara, Theorem 5.1
and Theorem 5.10. The geometric identification of the weighted graph is a
published input. The lemmas here verify the basis changes and endpoint slopes.
-/
namespace PlumbingString

abbrev Ray := ℤ × ℤ

def advance (k : ℤ) (u v : Ray) : Ray :=
  (k * v.1 - u.1, k * v.2 - u.2)

def det (u v : Ray) : ℤ := u.1 * v.2 - v.1 * u.2

def Span (u v w : Ray) : Prop :=
  ∃ a b : ℤ, w.1 = a * u.1 + b * v.1 ∧ w.2 = a * u.2 + b * v.2

theorem det_step (k : ℤ) (u v : Ray) : det v (advance k u v) = det u v := by
  unfold det advance
  dsimp
  ring

theorem span_step (k : ℤ) (u v w : Ray) :
    Span v (advance k u v) w ↔ Span u v w := by
  constructor
  · rintro ⟨a, b, hx, hy⟩
    refine ⟨-b, a + k*b, ?_, ?_⟩
    · rw [hx]; dsimp [advance]; ring
    · rw [hy]; dsimp [advance]; ring
  · rintro ⟨a, b, hx, hy⟩
    refine ⟨b + k*a, -a, ?_, ?_⟩
    · rw [hx]; dsimp [advance]; ring
    · rw [hy]; dsimp [advance]; ring

theorem gcd_step (k : ℤ) (u v : Ray) :
    v.1.gcd (advance k u v).1 = u.1.gcd v.1 := by
  change v.1.gcd (k*v.1 - u.1) = u.1.gcd v.1
  rw [Int.gcd_mul_right_sub_right, Int.gcd_comm]

def finish : List ℤ → Ray → Ray → Ray × Ray
  | [], u, v => (u, v)
  | k :: ks, u, v => finish ks v (advance k u v)

theorem finish_invariants (ks : List ℤ) (u v : Ray) :
    det (finish ks u v).1 (finish ks u v).2 = det u v ∧
    Int.gcd (finish ks u v).1.1 (finish ks u v).2.1 = Int.gcd u.1 v.1 ∧
    ∀ w, Span (finish ks u v).1 (finish ks u v).2 w ↔ Span u v w := by
  induction ks generalizing u v with
  | nil => exact ⟨rfl, rfl, fun _ => Iff.rfl⟩
  | cons k ks ih =>
    obtain ⟨hd, hg, hs⟩ := ih v (advance k u v)
    exact ⟨hd.trans (det_step k u v), hg.trans (gcd_step k u v),
      fun w => (hs w).trans (span_step k u v w)⟩

def first (n : ℤ) : Ray := (n, 0)
def second (n m : ℤ) : Ray := (n-m, 1)

theorem initial_span (n m : ℤ) (w : Ray) :
    Span (first n) (second n m) w ↔ n ∣ w.1 + m * w.2 := by
  constructor
  · rintro ⟨a, b, hx, hy⟩
    refine ⟨a+b, ?_⟩
    rw [hx, hy]
    dsimp [first, second]
    ring
  · rintro ⟨c, hc⟩
    refine ⟨c-w.2, w.2, ?_, ?_⟩
    · dsimp [first, second]; nlinarith only [hc]
    · simp [first, second]

/-- The digit in the negative continued fraction is the upper integer part. -/
def digit (a b : ℤ) : ℤ := -((-a) / b)

theorem next_coordinate (u v : Ray) :
    (advance (digit u.1 v.1) u v).1 = (-u.1) % v.1 := by
  dsimp [advance, digit]
  nlinarith only [Int.emod_add_mul_ediv (-u.1) v.1]

def digits (a b : ℤ) : List ℤ :=
  if _h : 0 < b then digit a b :: digits b ((-a) % b) else []
termination_by b.toNat
decreasing_by exact (Int.toNat_lt_toNat _h).2 (Int.emod_lt_of_pos _ _h)

theorem terminal (u v : Ray) (hu : 0 ≤ u.1) (hv : 0 ≤ v.1) :
    0 ≤ (finish (digits u.1 v.1) u v).1.1 ∧
      (finish (digits u.1 v.1) u v).2.1 = 0 := by
  rw [digits]
  split
  next h =>
    simp only [finish]
    let t := advance (digit u.1 v.1) u v
    have ht : t.1 = (-u.1)%v.1 := next_coordinate u v
    have hr := terminal v t hv (ht ▸ Int.emod_nonneg _ (ne_of_gt h))
    rw [ht] at hr
    exact hr
  next h => exact ⟨hu, by change v.1 = 0; omega⟩
termination_by v.1.toNat
decreasing_by
  rw [next_coordinate]
  have hpos : 0 < v.1 := by omega
  exact (Int.toNat_lt_toNat hpos).2 (Int.emod_lt_of_pos _ hpos)

/-- Endpoint coordinates and the integral edge lattice, also when m=n. -/
theorem normalized_string (n m : ℤ) (hn : 0 < n) (hm : m ≤ n) :
    let uv := finish (digits n (n-m)) (first n) (second n m)
    uv.2.1 = 0 ∧ uv.1.1 = (Int.gcd n m : ℤ) ∧
    (Int.gcd n m : ℤ) * uv.2.2 = n ∧
    ∀ w, Span uv.1 uv.2 w ↔ n ∣ w.1 + m*w.2 := by
  let uv := finish (digits n (n-m)) (first n) (second n m)
  change uv.2.1 = 0 ∧ uv.1.1 = (Int.gcd n m : ℤ) ∧
    (Int.gcd n m : ℤ) * uv.2.2 = n ∧
    ∀ w, Span uv.1 uv.2 w ↔ n ∣ w.1 + m*w.2
  have ⟨hleft, hzero⟩ := terminal (first n) (second n m) (le_of_lt hn) (sub_nonneg.mpr hm)
  change 0 ≤ uv.1.1 at hleft
  change uv.2.1 = 0 at hzero
  have ⟨hd, hg, hs⟩ := finish_invariants (digits n (n-m)) (first n) (second n m)
  change Int.gcd uv.1.1 uv.2.1 = Int.gcd n (n-m) at hg
  rw [hzero, Int.gcd_zero_right, Int.gcd_self_sub_right] at hg
  have hg' : uv.1.1 = (Int.gcd n m : ℤ) :=
    (Int.natAbs_of_nonneg hleft).symm.trans (congrArg (fun x : ℕ => (x : ℤ)) hg)
  change uv.1.1 * uv.2.2 - uv.2.1 * uv.1.2 = n * 1 - (n-m) * 0 at hd
  rw [hzero, hg'] at hd
  refine ⟨hzero, hg', by simpa using hd, fun w => ?_⟩
  exact (hs w).trans (initial_span n m w)

#print axioms PlumbingString.normalized_string

end PlumbingString
