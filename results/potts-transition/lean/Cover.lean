/- This modification exposes the fork budget. -/
import Cost
import Union
import World
import Geometry

/- Fork a crossing while retaining an arbitrary
   background event. Apply the induction twice, without decoupling. -/
namespace Potts
variable {d q : Nat} {t : Odds} {N : Nat}

theorem forkBudget (hd : 1000000000 ≤ d) (k : Nat)
    (x : V d) (E : State d q → Prop) (b M : Nat)
    (h : ∀ xs, Leaves x k xs →
      b * (2^(d^2/1000))^xs.length *
        mass d q t N (fun f => E f ∧ ∀ z ∈ xs, Cross z (d^2) f) ≤ M) :
    b * 2^bits d k * mass d q t N (fun f => E f ∧ Cross x (R d k) f) ≤ M := by
  induction k generalizing x E b with
  | zero =>
    have h0 := h [x] (.leaf x)
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.pow_one,
      List.mem_singleton, forall_eq] at h0
    simp only [R, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b
      (Nat.pow_le_pow_right (by decide) (bits_base hd)))) h0
  | succ k ih =>
    let D := cube d (4*R d k)
    let y := fun (v : V d) (i : Fin d) => v i + x i
    let F := fun v f => (E f ∧ Cross x (R d k) f) ∧
      dist x (y v) = 4*R d k ∧ Cross (y v) (R d k) f
    let C := 2^bits d k
    have per : ∀ v ∈ D, b*C*C * mass d q t N (F v) ≤ M := by
      intro v _
      let E' := fun f => (E f ∧ Cross x (R d k) f) ∧ dist x (y v) = 4*R d k
      apply Nat.le_trans (Nat.mul_le_mul_left _ (eventBound
        (F := fun f => E' f ∧ Cross (y v) (R d k) f)
        (by intro f _ _ hf; exact ⟨⟨hf.1,hf.2.1⟩,hf.2.2⟩)))
      apply ih (y v) E' (b*C)
      intro ys hy
      let W := (2^(d^2/1000))^ys.length
      let E'' := fun f => (E f ∧ dist x (y v) = 4*R d k) ∧ ∀ z ∈ ys, Cross z (d^2) f
      rw [show b*C*W = b*W*C by grind]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (eventBound
        (F := fun f => E'' f ∧ Cross x (R d k) f)
        (by intro f _ _ hf; exact ⟨⟨⟨hf.1.1.1,hf.1.2⟩,hf.2⟩,hf.1.1.2⟩)))
      apply ih x E'' (b*W)
      intro xs hx
      by_cases hv : dist x (y v) = 4*R d k
      · have both := h (xs ++ ys) (.fork hv hx hy)
        rw [List.length_append, Nat.add_comm xs.length, Nat.pow_add, ← Nat.mul_assoc] at both
        refine Nat.le_trans (Nat.mul_le_mul_left _ (eventBound ?_)) both
        intro f _ _ hf
        refine ⟨hf.1.1.1, fun z hz => ?_⟩
        exact (List.mem_append.mp hz).elim (hf.2 z) (hf.1.2 z)
      · have hz : mass d q t N (fun f => E'' f ∧ ∀ z ∈ xs, Cross z (d^2) f) = 0 := by
          unfold mass
          induction worlds d q N <;> simp_all [E'']
        simp [hz]
    have hu := unionBound (t := t) (N := N) D
      (fun f => E f ∧ Cross x (R d (k+1)) f) F (b*C*C) M (by
        intro f hw hp hf
        obtain ⟨z,hz,hx,hy⟩ := split_cross (path_color hw hp) hf.2
        let v : V d := fun i => z i - x i
        have he : y v = z := by funext i; simp [y,v]
        refine ⟨v, cube_dist (by rw [shifted_dist,hz]; exact Nat.le_refl _), ?_⟩
        unfold F
        rw [he]
        exact ⟨⟨hf.1,hx⟩,hz,hy⟩) per
    have len : D.length = (2*(4*R d k)+1)^d := cube_len _ _
    have hpos : 0 < D.length := by rw [len]; exact Nat.pow_pos (by omega)
    apply Nat.le_of_mul_le_mul_left _ hpos
    refine Nat.le_trans ?_ hu
    rw [← Nat.mul_assoc, Nat.mul_left_comm D.length b, Nat.mul_assoc b C C]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b (by rw [len]; exact bits_step hd k))

theorem cover {k : Nat} (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (_ : 2 * R d k < N) (h : AlongLeaves d q t k N) :
    2^k * mass d q t N (Cross (zero d) (R d k)) < mass d q t N (fun _ => True) := by
  have hu := forkBudget (t := t) (N := N) hd k (zero d) (fun _ => True) 1
    (mass d q t N (fun _ => True)) (by
      intro xs hx
      simpa using h xs hx)
  simp only [Nat.one_mul, true_and] at hu
  rcases Nat.eq_zero_or_pos (mass d q t N (Cross (zero d) (R d k))) with he|hp
  · rw [he, Nat.mul_zero]
    exact mass_pos (by omega) t N
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide) (bits_gt hd k)) hp) hu

#print axioms cover
end Potts

namespace Potts
/-- Exactly the remaining four hypotheses from Route. -/
structure Remaining (d q : Nat) : Prop where
  comparison : ∀ s t : Odds, s.u*t.v < t.u*s.v → Ordered d q s →
    t.u+t.v ≤ 2*d*t.u ∧ ∃ c : Nat, ∀ r : Nat, ∃ M : Nat, ∀ N ≥ M,
      mass d q t N (fun _ => True) ≤ c * mass d q t N (Cross (zero d) r)
  pressure : ∀ t, Small d q t → Branch d q t
  domination : ∀ t : Odds, t.u+t.v ≤ 2*d*t.u → Small d q t →
    ∀ k, ∃ M : Nat, ∀ N ≥ M, Sparse d q t k N
  paths : ∀ t k N, 2 * R d k < N → Branch d q t → Sparse d q t k N →
    AlongLeaves d q t k N

theorem uniform_of_four {d q : Nat} (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (h : Remaining d q) : Claim d q :=
  main_of_inputs ⟨h.comparison, h.pressure, h.domination, h.paths,
    fun _ _ _ => cover hd hq⟩

#print axioms uniform_of_four
end Potts
