import Representation
import TraceChar
import MinQuad
import CharPower
import RootDescend

namespace Width.GenericModel
noncomputable section
open Polynomial

variable {n : ℕ}

set_option maxHeartbeats 600000 in
theorem spectral (A : AmitsurInputs) (I : Moments.Spenko.Inputs n) (hn : 2 ≤ n)
    (p : Poly ℂ) (nc : Noncentral n p) :
    ∃ (r : (R n)[X]) (d : ℕ), r.Monic ∧ 2 ≤ r.natDegree ∧
      0 < d ∧ n = r.natDegree * d ∧ (r.natDegree = 2 → Binary ℂ n) ∧
      (r.map (algebraMap (R n) (L n))).Separable ∧
      aeval (incl n (value n p)) (r.map (algebraMap (R n) (L n))) = 0 ∧
      (incl n (value n p)).charpoly = r.map (algebraMap (R n) (L n)) ^ d := by
  obtain ⟨K,D,_,_,_,_,_,_,_,_,_,i,inj,den⟩ := A.amitsur n hn
  let _ : CharZero K := ⟨fun a b e => Nat.cast_injective (R := ℂ)
    ((algebraMap ℂ K).injective (by simpa only [map_natCast] using e))⟩
  obtain ⟨alg,φ,hφ,ht⟩ := representation (K := K) I hn i.toRingHom inj den
  let _ : CharZero (L n) := ⟨fun a b e => Nat.cast_injective (R := K)
    ((algebraMap K (L n)).injective (by simpa only [map_natCast] using e))⟩
  let a := value n p
  let x := i a
  let m := minpoly K x
  have nx : x ∉ Set.center D := by
    intro hx
    apply (noncentral_iff p).mp nc
    apply (center_value p).mp
    rw [Semigroup.mem_center_iff]
    intro b
    apply inj
    rw [map_mul, map_mul]
    exact (Semigroup.mem_center_iff.mp hx) (i b)
  have hk := Division.two_le_natDegree_minpoly (K := K) nx
  have im := IsIntegral.of_finite K x
  have hm : m.Monic := minpoly.monic im
  have hi : Irreducible m := minpoly.irreducible im
  have ha : aeval (incl n a) m = 0 := by
    have e : φ x = incl n a := hφ a
    rw [← e, aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨χ,hχ⟩ := TraceChar.exists_map_eq_charpoly_of_trace_pow (K := K)
    (incl n a) (fun j => by rw [← map_pow]; exact ht _)
  obtain ⟨d,hd,he⟩ := CharPower.charpoly_eq_pow_fin (incl n a) m hi hm ha χ hχ
  have hd' : 0 < d := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at he; omega)
  let f := algebraMap K (L n)
  let g := algebraMap (R n) (L n)
  have hc : (m.map f) ^ d = a.val.charpoly.map g := by
    rw [hd,Polynomial.map_pow] at hχ
    rw [← Matrix.charpoly_map]
    exact hχ
  obtain ⟨r,hr⟩ := RootDescend.exists_map_eq_of_pow_eq_map_mvPolynomial
    (hm.map f) hd' hc
  have injg := IsFractionRing.injective (R n) (L n)
  have rm : r.Monic := by
    unfold Monic
    apply injg
    rw [map_one, ← leadingCoeff_map_of_injective injg, hr]
    exact hm.map f
  have rd : r.natDegree = m.natDegree := by
    rw [← rm.natDegree_map g,hr,hm.natDegree_map]
  refine ⟨r,d,rm,rd.symm ▸ hk,hd',by rw [rd,he],?_,?_,?_,?_⟩
  · intro h
    exact (Challenge.test_iff n).mp (test_of_element i inj den
      (Division.exists_noncentral_sq_mem_center (K := K) (x := x) (rd.symm.trans h)))
  · rw [hr]
    exact hi.separable.map
  · rw [hr, aeval_map_algebraMap]
    exact ha
  · rw [hr, hc]
    exact Matrix.charpoly_map a.val g
end
end Width.GenericModel
