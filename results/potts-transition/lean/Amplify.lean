import Pin
import TiltRatio
import Union

/- Amplify a putative gap using disjoint tests on
   one periodic graph. No uniformity in the radius is assumed. -/
namespace Potts.FK
open Potts.Transfer
open scoped Classical
variable {d q N r h : Nat} {s t : Odds} {xs : List (V d)}

theorem test_lattice (hq : 0 < q)
    (hh : 0 < h) (hst : (h+1)*(s.u*t.v) ≤ h*(s.v*t.u))
    (hsep : xs.Pairwise fun x y => ∀ z, dist x z ≤ r → dist y z ≤ r → False)
    (hbox : ∀ x ∈ xs, ∀ z, dist x z ≤ r → z ∈ cube d N) :
    Lattice (tipped (law q N s []) (test N r) h xs) (law q N t []) := by
  intro a b
  have he := tilt_le (ks := edgeKeys d N) (xs := xs) (E := test N r)
    (fun x e => dist x e.1 ≤ r) hh hst
    (hsep.imp (fun hxy (e : Edge d) => hxy e.1)) (by
      intro x hx c f heq hc
      apply reachesMono hc
      intro e hy
      have hz := hbox x hx _ hy
      rw [wrapCube hz, heq e ((memEdgeKeys e).mpr hz) hy]
      exact id) a b
  have hm := mult_lattice (N := N) (ps := []) (qs := []) hq (fun _ he => he) a b
  unfold tipped law
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul he hm) _)
  · exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_of_eq (by ac_rfl)

theorem amplify {A Z B D : Nat} (hq : 0 < q) (hz : 0 < Z)
    (hst : s.u*t.v < t.u*s.v) (ps : List (V d))
    (hsep : xs.Pairwise fun x y => ∀ z, dist x z ≤ r → dist y z ≤ r → False)
    (hbox : ∀ x ∈ xs, ∀ z, dist x z ≤ r → z ∈ cube d N)
    (hlen : (s.u*t.v+1)*D*q*(ps.length+1) ≤ xs.length)
    (hlo : mass d q t N (fun _ => True) ≤ D*B)
    (hle : B ≤ mass d q t N (fun _ => True))
    (hb : ∀ x ∈ xs, mass d q t N (arm x r) ≤ B)
    (ha : ∀ x ∈ xs, A * mass d q s N (pins ps) ≤
        Z * mass d q s N (fun f => pins ps f ∧ arm x r f)) :
    A * mass d q t N (fun _ => True) ≤ 2*B*Z := by
  have hh := Nat.mul_pos s.hu t.hv
  have ht : (s.u*t.v+1)*(s.u*t.v) ≤ s.u*t.v*(s.v*t.u) := by
    rw [Nat.mul_comm (s.u*t.v+1), Nat.mul_comm s.v t.u]
    exact Nat.mul_le_mul_left _ hst
  apply tiltContradiction hz (mass_pos hq _ _) hh hq hle hlo (Nat.le_refl _) hlen
  rw [free_mass hq]
  apply product_comparison (w := law q N s []) (p := law q N s ps) (E := test N r)
    test_inc _ _ (law_lattice hq _ (fun _ hi => hi)) _ _ (law_sub hq _) (cost_pins hq _ _)
  · intro ys hy
    exact test_lattice hq hh ht (hsep.sublist hy) (fun x hx => hbox x (hy.subset hx))
  · intro x hx
    rw [← free_arm hq]
    exact hb x hx
  · rw [← pins_mass hq]
    exact pins_pos hq _ _ _
  · intro x hx
    rw [← pins_mass hq, ← pins_arm hq]
    exact ha x hx

theorem wired_pins (n : Nat) :
    @wired d q n = pins (rimKeys d n) := by
  funext f
  simp [wired, pins, rimKeys]

theorem pinned_hit {n : Nat} (hq : 0 < q) (hr : r ≤ n) (ps : List (V d)) :
    hit d q s n * mass d q s n (fun f => wired n f ∧ pins ps f) ≤
    mass d q s n (wired n) *
      mass d q s n (fun f => (wired n f ∧ pins ps f) ∧ arm (zero d) r f) := by
  have h : hit d q s n ≤ mass d q s n (fun f => wired n f ∧ arm (zero d) r f) := by
    apply eventBound
    intro f _ _ hf
    exact ⟨hf.1, (reachesIffPath f _).mp (reachesFromRim hr hf.2)⟩
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  have he (f : State d q) : (wired n f ∧ pins ps f) = pins (rimKeys d n ++ ps) f := by
    rw [wired_pins]
    simp only [pins, List.forall_mem_append]
  simp only [he]
  simp only [wired_pins]
  exact raise_pins hq _ _ (fun _ hx => List.mem_append_left _ hx)

end Potts.FK
