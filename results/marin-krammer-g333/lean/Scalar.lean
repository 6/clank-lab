import Frame
import Twist

/- Compute Δ using only the determinant of s₃. -/
namespace Marin.Rigidity
open Module Slot
open Explicit (Ix Mat exponential)
noncomputable section

variable {G F K : Type} [Group G] [Field F] [CharZero F] [Field K]
variable {g : Fin 4 → G} {R : Rep G F} {braid : G → Mirror → Prop}

lemma scalar_det {ι : Type} [Fintype ι] (z : K) :
    LinearMap.det (z • (1 : Module.End K (ι → K))) = z ^ Fintype.card ι := by
  rw [LinearMap.det_smul, map_one, mul_one]
  simp

lemma scalar (M : G →* Module.End K (Vec K)) (rel : Laws g)
    (B : Basis Slot K (Vec K)) (genB : ∀ j, B j = M (word g j) (B v))
    {L : K} (ev : M (g 0) (B v) = L • B v)
    (line : ∀ z, M (g 0) z = L • z → ∃ a : K, z = a • B v)
    (det : LinearMap.det (M (g 0)) = L) :
    ∃ z : K, M (delta g) = z • 1 ∧ z^9 = L^6 := by
  obtain ⟨ds, dw⟩ := central rel
  obtain ⟨z, hz⟩ := line (M (delta g) (B v)) (by
    rw [← End.mul_apply, ← map_mul, ds.symm.eq, map_mul, End.mul_apply, ev, map_smul])
  have whole : M (delta g) = z • 1 := by
    apply B.ext
    intro j
    rw [genB j, ← End.mul_apply, ← map_mul, (dw j).eq, map_mul, End.mul_apply, hz,
        map_smul, LinearMap.smul_apply, End.one_apply]
  let χ := (LinearMap.det : Module.End K (Vec K) →* K).comp M
  have sn : χ (g 0) = L := det
  have ti (i : Fin 3) : χ (g i.succ) = L := by
    have eq : g i.succ = (g 0 * g i.succ) * g 0 * (g 0 * g i.succ)⁻¹ := by
      rw [rel.braid, mul_assoc (g i.succ), mul_inv_cancel_right]
    rw [eq, map_mul, map_mul χ (g 0 * g i.succ), sn, mul_comm _ L, mul_assoc,
        ← map_mul, mul_inv_cancel, map_one, mul_one]
  have total : χ (delta g) = L^6 := by
    simp only [delta, D, map_mul, sn, show χ (g 1) = L from ti 0, show χ (g 2) = L from ti 1]
    ring
  refine ⟨z, whole, ?_⟩
  change LinearMap.det (M (delta g)) = _ at total
  rw [whole, scalar_det] at total
  simpa [Vec, Ix] using total

theorem normalize (f : PowerSeries F →+* K) (hf : Function.Injective f)
    (cl : CorranLeeLee221 braid g) (red : Marin22 R braid)
    {L : K} {u : PowerSeries F} (hu : PowerSeries.constantCoeff F u = 1)
    (lu : L*f u^3 = 1) (h : ∃ z : K, act f R (delta g) = z • 1 ∧ z^9 = L^6) :
    act f R (delta g) = (f u ^ 2)⁻¹ • 1 := by
  obtain ⟨z, hz, zn⟩ := h
  let a := R (delta g) (idx v) (idx v)
  have eq : f a = z := by
    unfold a
    rw [← act_e, hz, LinearMap.smul_apply, End.one_apply]
    simp [e]
  have ac : PowerSeries.constantCoeff F a = 1 := by
    unfold a
    rw [← act_e, (reduced_words cl red).2]
    simp [e]
  have hn : (a*u^2)^9 = 1 := by
    apply hf
    rw [map_pow, map_mul, map_pow, eq, map_one, mul_pow, zn,
        show (f u ^ 2)^9 = (f u ^ 3)^6 by ring, ← mul_pow, lu, one_pow]
  have hc := normalized _ (by rw [map_mul, map_pow, ac, hu, one_pow, one_mul]) hn
  have eq1 := congrArg f hc
  rw [map_mul, map_pow, eq, map_one] at eq1
  rw [hz, eq_inv_of_mul_eq_one_left eq1]

#print axioms normalize
#print axioms scalar
end
end Marin.Rigidity
