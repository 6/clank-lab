import MoveSpread
import MoveGrow

/- The remaining dyadic fee telescopes exactly. -/
namespace Potts.FlowTest
open Cut Network SliceFinite
open scoped Classical
variable {d N Q s k : Nat}

variable {a : V d} {bs : List (V d)}

theorem dyadic (hd : 1000000000 ≤ d) (hc : Thin bs) (r : Nat)
    (ha : ∀ b ∈ bs, dist a b + 7 + 12*2^r ≤ N) :
    ∃ us : List (V d), gridOK (2^r) us ∧
      Link N (energy d bs.length) (reserveFee 1 - reserveFee (2^r))
        (paySites (unitMass d 6) (bases bs 6)) (filled bs us) := by
  induction r with
  | zero =>
    rw [Nat.pow_zero,Rat.sub_self]
    refine ⟨[zero d],?_,?_⟩
    · simp [gridOK,zero,dist,List.map_const']
    · have he : cloud (bases bs 6) [zero d] = bases bs 6 := by
        have h (x : V d) : place x 1 (zero d) = x := by funext i; simp [place,zero]
        simp [cloud,h]
      unfold filled
      rw [he]
      simpa [Rat.div_def,show (1 : Rat)⁻¹ = 1 by decide +kernel,Rat.mul_one] using (Link.same (N := N) (B := energy d bs.length)
        (paySites (unitMass d 6) (bases bs 6)))
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^r)] at ha ⊢
    obtain ⟨us,hu,hl⟩ := ih (by intro b hb; have := ha b hb; omega)
    have hs : 0 < 2^r := Nat.pow_pos (by decide)
    obtain ⟨vs,hg,hv⟩ := grid_grow hd hs hu
    have ht := doubling hd hs hc (N := N) (a := a)
      (by intro b hb; have := ha b hb; omega) hg
    refine ⟨vs,hv,(hl.join ht).mono ?_⟩
    have := grow_sum hs
    grind

theorem spread (hd : 1000000000 ≤ d) (hc : Thin bs)
    (hs : bs.Pairwise (fun x y => 20 < dist x y)) (r : Nat)
    (ha : ∀ b ∈ bs, dist a b + 7 + 12*2^r ≤ N) :
    ∃ us : List (V d), gridOK (2^r) us ∧
      Link N (energy d bs.length) (91/100)
        (paySites (unitMass d 0) (bases bs 0)) (filled bs us) := by
  obtain ⟨us,hu,hg⟩ := dyadic hd hc r ha
  have hl := start_six hd hs (a := a) (N := N) (by intro b hb; have := ha b hb; omega)
  refine ⟨us,hu,(hl.join hg).mono ?_⟩
  have h : 0 < reserveFee (2^r) :=
    divpos' (by decide) (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr (Nat.pow_pos (by decide))))
  have : (85/100 : Rat) + reserveFee 1 = 91/100 := by decide +kernel
  grind

#print axioms spread
end Potts.FlowTest
