import Witness

/- Recover multiplicities from a lifted line,
   a quadratic relation modulo it and the four transpositions at h = 0. -/
namespace Marin.Rigidity
open Module Slot
open Explicit (Ix)
noncomputable section
set_option maxHeartbeats 1000000
variable {K F : Type} [Field K] [Field F] [CharZero F]

def left : Fin 4 → Slot
  | 0 => X 0 | 1 => X 1 | 2 => X 2 | 3 => Slot.P
def right : Fin 4 → Slot
  | 0 => A 0 | 1 => A 1 | 2 => A 2 | 3 => Q

lemma paired (S : Module.End K (Vec K)) (L q r : K)
    (B : Basis Slot K (Vec K)) (neg pos : Fin 4 → Vec K)
    (ev : S (B v) = L • B v)
    (en : ∀ i, S (neg i) = (-r) • neg i) (ep : ∀ i, S (pos i) = q • pos i)
    (recover : ∀ (W : Submodule K (Vec K)), B v ∈ W →
      (∀ i, neg i ∈ W) → (∀ i, pos i ∈ W) →
      (∀ i, B (left i) ∈ W) ∧ (∀ i, B (right i) ∈ W)) :
    Spectrum S L q r := by
  let z : Ix → Vec K := ![B v, neg 0, neg 1, neg 2, neg 3, pos 0, pos 1, pos 2, pos 3]
  let W := Submodule.span K (Set.range z)
  have mem (j) : z j ∈ W := Submodule.subset_span (Set.mem_range_self j)
  have mv : B v ∈ W := mem 0
  have mn (i) : neg i ∈ W := by
    fin_cases i
    · exact mem 1
    · exact mem 2
    · exact mem 3
    · exact mem 4
  have mp (i) : pos i ∈ W := by
    fin_cases i
    · exact mem 5
    · exact mem 6
    · exact mem 7
    · exact mem 8
  obtain ⟨mx,my⟩ := recover W mv mn mp
  have spans : ⊤ ≤ W := by
    rw [← B.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rcases j with _|i|i|_|_
    · exact mv
    · fin_cases i
      · exact mx 0
      · exact mx 1
      · exact mx 2
    · fin_cases i
      · exact my 0
      · exact my 1
      · exact my 2
    · exact mx 3
    · exact my 3
  refine ⟨basisOfTopLeSpanOfCardEqFinrank z spans (finrank_fintype_fun_eq_card K).symm, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  intro i
  fin_cases i
  · exact ev
  · exact en 0
  · exact en 1
  · exact en 2
  · exact en 3
  · exact ep 0
  · exact ep 1
  · exact ep 2
  · exact ep 3

lemma blocks (S : Module.End K (Vec K)) (L q r : K)
    (qr : q*r = 1) (sep : q+r ≠ 0) (nd : L^2-1-(q-r)*L ≠ 0)
    (B : Basis Slot K (Vec K)) (ev : S (B v) = L • B v)
    (pairs : ∀ i, S (B (left i)) = B (right i))
    (rangeD : ∀ z, ∃ a : K, defect S (q-r) z = a • B v) :
    Spectrum S L q r := by
  let x i := B (left i)
  let y i := B (right i)
  choose c hc using fun i => rangeD (x i)
  let k i := c i / (L^2-1-(q-r)*L)
  let a i := x i - k i • B v
  let b i := S (a i)
  have hx (i) : S (x i) = y i := pairs i
  have hb (i) : b i = y i - (k i * L) • B v := by
    rw [← smul_smul, ← ev, ← hx, ← map_smul, ← map_sub]
  have recB (i) : S (b i) = a i + (q-r) • b i := by
    have h : defect S (q-r) (B v) = (L^2-1-(q-r)*L) • B v := by
      rw [defect_apply, ev, map_smul, ev, smul_smul, smul_smul, pow_two, sub_smul,
        sub_smul, one_smul]
    have z : defect S (q-r) (a i) = 0 := by
      rw [show a i = x i - k i • B v from rfl, map_sub, map_smul, hc, h,
          smul_smul, show k i * _ = c i from div_mul_cancel₀ _ nd, sub_self]
    rw [defect_apply] at z
    change S (b i) - a i - (q-r) • b i = 0 at z
    exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp z)
  let neg i := b i - q • a i
  let pos i := b i + r • a i
  have en (i) : S (neg i) = (-r) • neg i := by
    unfold neg
    rw [map_sub, map_smul, recB, show S (a i) = b i from rfl]
    generalize a i = A', b i = B'
    match_scalars <;> first | ring1 | linear_combination -qr
  have ep (i) : S (pos i) = q • pos i := by
    unfold pos
    rw [map_add, map_smul, recB, show S (a i) = b i from rfl]
    generalize a i = A', b i = B'
    match_scalars <;> first | ring1 | linear_combination -qr
  refine paired S L q r B neg pos ev en ep ?_
  intro W mv mn mp
  have ma (i) : a i ∈ W := by
    have eq : pos i - neg i = (q+r) • a i := by unfold pos neg; module
    rw [← inv_smul_smul₀ sep (a i), ← eq]
    exact W.smul_mem _ (W.sub_mem (mp i) (mn i))
  have mx (i) : x i ∈ W := by
    simpa only [a, sub_add_cancel] using W.add_mem (ma i) (W.smul_mem (k i) mv)
  have my (i) : y i ∈ W := by
    have mb : b i ∈ W := by
      simpa only [neg, sub_add_cancel] using W.add_mem (mn i) (W.smul_mem q (ma i))
    rw [hb] at mb
    simpa using W.add_mem mb (W.smul_mem (k i * L) mv)
  exact ⟨mx,my⟩
end
end Marin.Rigidity
