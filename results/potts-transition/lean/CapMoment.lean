import GridCap
import Entropy

/- Clear the actual Boltzmann denominators.
   Reserve 2d exponent units for the two copies from clipping. -/
namespace Potts.Cut
variable {d q N : Nat} {t : Odds}

private theorem castSum {α : Type} (xs : List α) (w : α → Nat) :
    ((xs.map w).sum : Rat) = total xs (fun s => (w s : Rat)) := by
  unfold total
  induction xs <;> simp_all [Rat.natCast_add]

private theorem encode {A v B : Nat} {r : Rat} (he : (v : Rat)*r = A) (k : Nat) (hk : k ≤ B) :
    ((A^k*v^(B-k) : Nat) : Rat) = (v : Rat)^B * r^k := by
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_pow,← he,Grid.mul_pow]
  conv => rhs; lhs; arg 2; rw [← Nat.add_sub_of_le hk]
  rw [power_add]
  grind

theorem moment_of_cap (hN : 0 < N) (hq : 0 < q) (ha : AtRisk d q t)
    {T : (V d → Fin q) → Nat} {F J K : Nat} {j : Fin q}
    (ht : ∀ s, T s ≤ F) (hk : J + 2*d ≤ K) (hc : Cap N j T J) :
    Moment t (ensemble d q N hq) (boltz t N) T K := by
  let r : Rat := (↑(t.u+t.v : Nat) : Rat)/t.v
  have hv := Rat.natCast_pos.mpr t.hv
  have he : (t.v : Rat) * r = ↑(t.u+t.v : Nat) := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by grind)
  have hr : 1 ≤ r := by
    apply Rat.le_of_mul_le_mul_left _ hv
    rw [he,Rat.mul_one]
    exact Rat.natCast_le_natCast.mpr (by omega)
  let A := t.u+t.v
  let Y (s) := A^(T s)*t.v^(F-T s)
  refine ⟨t.v^F,Y,Nat.pow_pos t.hv,?_,?_⟩
  · intro s _
    unfold Y
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel (ht s),Nat.mul_comm]
  let xs := ensemble d q N hq
  let M := d*(cube d N).length
  let v := (t.v : Rat)
  have hw (s : V d → Fin q) : (boltz t N s : Rat) = v^M * r^(energy N s) := by
    rw [boltz_eq]
    exact encode he _ (energy_le s)
  have hy (s) : (Y s : Rat) = v^F * r^(T s) := encode he _ (ht s)
  have hb : (2 : Rat) ≤ r^(2*d) := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n := 2*d) hv)
    rw [Rat.mul_comm (r^_),← Grid.mul_pow,he]
    simpa only [Rat.natCast_mul,Rat.natCast_pow,show ((2 : Nat) : Rat) = 2 from rfl] using
      Rat.natCast_le_natCast.mpr (blockGain ha)
  have hh := fromCap hN hq hc r hr
  rw [linear] at hh
  have hh' := Rat.le_trans hh (monoSum xs (g := fun s => r^K*r^(energy N s)) (by
    intro s
    rw [← power_add]
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hb
      (Rat.le_of_lt (Rat.pow_pos (by grind)))) ?_
    rw [← power_add]
    exact Grid.expMono hr (by omega)))
  have hh'' := Rat.mul_le_mul_of_nonneg_left hh'
    (Rat.le_of_lt (Rat.pow_pos hv) : 0 ≤ v^(K+M+F))
  rw [linear,linear] at hh''
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,castSum, Rat.natCast_mul,castSum,linear,linear]
  have le {a b : Rat} (e : a = b) : a ≤ b := e ▸ Rat.le_refl
  refine Rat.le_trans (le ?_) (Rat.le_trans hh'' (le ?_)) <;>
    unfold total <;> apply congrArg List.sum <;> apply List.map_congr_left <;> intro s _
  · rw [Rat.natCast_mul,hw,hy,Rat.natCast_pow,power_add,power_add,power_add]
    unfold v
    grind
  · rw [Rat.natCast_mul,hw,Rat.natCast_pow,Rat.natCast_pow,← he,Grid.mul_pow,
        power_add,power_add]
    unfold v
    grind

#print axioms moment_of_cap
end Potts.Cut
