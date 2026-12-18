import G4Defs
import Mathlib.Tactic.Linarith

noncomputable section
namespace Stump

/- An integer pair encodes a + b*z. Products are reduced using z² = -z - 1.
   The four entries of each table row are in row-major order. -/
abbrev Raw := ℤ × ℤ

def rawAdd (x y : Raw) : Raw :=
  (x.1 + y.1, x.2 + y.2)

def rawProd (x y : Raw) : Raw :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

structure RawMat where
  a : Raw
  b : Raw
  c : Raw
  d : Raw
  deriving DecidableEq

def rawMul (x y : RawMat) : RawMat :=
  ⟨rawAdd (rawProd x.a y.a) (rawProd x.b y.c),
   rawAdd (rawProd x.a y.b) (rawProd x.b y.d),
   rawAdd (rawProd x.c y.a) (rawProd x.d y.c),
   rawAdd (rawProd x.c y.b) (rawProd x.d y.d)⟩

private def rawOne : RawMat := ⟨(1,0), (0,0), (0,0), (1,0)⟩
private def rawS : RawMat := ⟨(0,1), (1,0), (0,0), (1,0)⟩
private def rawT : RawMat := ⟨(1,0), (0,0), (0,-1), (0,1)⟩

def evalRaw (z : ℂ) (x : Raw) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * z

theorem eval_add (z : ℂ) (x y : Raw) :
    evalRaw z (rawAdd x y) = evalRaw z x + evalRaw z y := by
  simp [evalRaw, rawAdd]
  ring

theorem eval_prod (z : ℂ) (hz : Root z) (x y : Raw) :
    evalRaw z (rawProd x y) = evalRaw z x * evalRaw z y := by
  unfold Root at hz
  simp [evalRaw, rawProd]
  linear_combination -(x.2 : ℂ) * (y.2 : ℂ) * hz

def evalMat (z : ℂ) (x : RawMat) : Mat :=
  !![evalRaw z x.a, evalRaw z x.b; evalRaw z x.c, evalRaw z x.d]

theorem eval_mul (z : ℂ) (hz : Root z) (x y : RawMat) :
    evalMat z (rawMul x y) = evalMat z x * evalMat z y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, rawMul, Matrix.mul_apply, Fin.sum_univ_two, eval_add, eval_prod z hz]

private theorem eval_one (z : ℂ) : evalMat z rawOne = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, rawOne, evalRaw]

private theorem eval_S (z : ℂ) : evalMat z rawS = S z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalMat, rawS, evalRaw, S]

private theorem eval_T (z : ℂ) : evalMat z rawT = T z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalMat, rawT, evalRaw, T]

private theorem root_im_ne_zero (z : ℂ) (hz : Root z) : z.im ≠ 0 := by
  intro him
  unfold Root at hz
  have h := congrArg Complex.re hz
  simp [pow_two, Complex.mul_re, him] at h
  nlinarith [sq_nonneg (z.re + 1/2)]

theorem evalRaw_injective (z : ℂ) (hz : Root z) :
    Function.Injective (evalRaw z) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hIm := congrArg Complex.im h
  simp [evalRaw, Complex.mul_im] at hIm
  have hbd : b = d := hIm.resolve_right (root_im_ne_zero z hz)
  subst d
  have hRe := congrArg Complex.re h
  simp [evalRaw, Complex.mul_re] at hRe
  subst c
  rfl

private theorem evalMat_injective (z : ℂ) (hz : Root z) :
    Function.Injective (evalMat z) := by
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  have ha : a = a' := evalRaw_injective z hz (by
    simpa [evalMat] using congrArg (fun m : Mat => m 0 0) h)
  have hb : b = b' := evalRaw_injective z hz (by
    simpa [evalMat] using congrArg (fun m : Mat => m 0 1) h)
  have hc : c = c' := evalRaw_injective z hz (by
    simpa [evalMat] using congrArg (fun m : Mat => m 1 0) h)
  have hd : d = d' := evalRaw_injective z hz (by
    simpa [evalMat] using congrArg (fun m : Mat => m 1 1) h)
  subst a' b' c' d'
  rfl

/- Explicitly enumerate the orbit of the identity under right multiplication.
   All finite checks below are kernel reductions of integer equalities. -/
def rawTable : Fin 24 → RawMat := ![
  ⟨(1, 0), (0, 0), (0, 0), (1, 0)⟩,
  ⟨(0, 1), (1, 0), (0, 0), (1, 0)⟩,
  ⟨(1, 0), (0, 0), (0, -1), (0, 1)⟩,
  ⟨(-1, -1), (1, 1), (0, 0), (1, 0)⟩,
  ⟨(0, 0), (0, 1), (0, -1), (0, 1)⟩,
  ⟨(0, 1), (1, 0), (1, 1), (0, 0)⟩,
  ⟨(1, 0), (0, 0), (1, 0), (-1, -1)⟩,
  ⟨(0, -1), (-1, 0), (0, -1), (0, 1)⟩,
  ⟨(0, 0), (0, 1), (1, 1), (0, 0)⟩,
  ⟨(1, 1), (-1, -1), (1, 0), (-1, -1)⟩,
  ⟨(-1, -1), (1, 1), (-1, 0), (1, 1)⟩,
  ⟨(0, 1), (1, 0), (0, 1), (0, -1)⟩,
  ⟨(1, 1), (-1, -1), (1, 1), (0, 0)⟩,
  ⟨(0, 0), (0, -1), (1, 0), (-1, -1)⟩,
  ⟨(0, 0), (0, 1), (-1, 0), (1, 1)⟩,
  ⟨(-1, 0), (0, 0), (0, 1), (0, -1)⟩,
  ⟨(0, -1), (-1, 0), (0, 0), (-1, 0)⟩,
  ⟨(-1, -1), (1, 1), (-1, -1), (0, 0)⟩,
  ⟨(-1, 0), (0, 0), (-1, 0), (1, 1)⟩,
  ⟨(0, 0), (0, -1), (0, 1), (0, -1)⟩,
  ⟨(1, 1), (-1, -1), (0, 0), (-1, 0)⟩,
  ⟨(0, -1), (-1, 0), (-1, -1), (0, 0)⟩,
  ⟨(-1, 0), (0, 0), (0, 0), (-1, 0)⟩,
  ⟨(0, 0), (0, -1), (-1, -1), (0, 0)⟩]
private def stepS : Fin 24 → Fin 24 := ![1, 3, 5, 0, 8, 10, 11, 12, 14, 15, 2, 17, 18, 19, 4, 21, 20, 6, 7, 23, 22, 9, 16, 13]
private def stepT : Fin 24 → Fin 24 := ![2, 4, 6, 7, 9, 8, 0, 13, 12, 1, 16, 14, 5, 3, 20, 18, 19, 21, 22, 10, 11, 23, 15, 17]
def inverseIndex : Fin 24 → Fin 24 := ![0, 3, 6, 1, 17, 13, 2, 11, 23, 10, 9, 7, 19, 5, 21, 18, 20, 4, 15, 12, 16, 14, 22, 8]
theorem rawTable_mem (z : ℂ) (hz : Root z) (i : Fin 24) : evalMat z (rawTable i) ∈ G4 z := by
  have hs : S z ∈ G4 z := Submonoid.subset_closure (by simp)
  have ht : T z ∈ G4 z := Submonoid.subset_closure (by simp)
  have h0 : evalMat z (rawTable 0) ∈ G4 z := by
    rw [show rawTable 0 = rawOne by decide, eval_one]; exact (G4 z).one_mem
  have h1 : evalMat z (rawTable 1) ∈ G4 z := by
    rw [show rawTable 1 = rawMul (rawTable 0) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h0 hs
  have h2 : evalMat z (rawTable 2) ∈ G4 z := by
    rw [show rawTable 2 = rawMul (rawTable 0) rawT by decide, eval_mul z hz, eval_T]
    exact (G4 z).mul_mem h0 ht
  have h3 : evalMat z (rawTable 3) ∈ G4 z := by
    rw [show rawTable 3 = rawMul (rawTable 1) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h1 hs
  have h4 : evalMat z (rawTable 4) ∈ G4 z := by
    rw [show rawTable 4 = rawMul (rawTable 1) rawT by decide, eval_mul z hz, eval_T]
    exact (G4 z).mul_mem h1 ht
  have h5 : evalMat z (rawTable 5) ∈ G4 z := by
    rw [show rawTable 5 = rawMul (rawTable 2) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h2 hs
  have h6 : evalMat z (rawTable 6) ∈ G4 z := by
    rw [show rawTable 6 = rawMul (rawTable 2) rawT by decide, eval_mul z hz, eval_T]
    exact (G4 z).mul_mem h2 ht
  have h7 : evalMat z (rawTable 7) ∈ G4 z := by
    rw [show rawTable 7 = rawMul (rawTable 3) rawT by decide, eval_mul z hz, eval_T]
    exact (G4 z).mul_mem h3 ht
  have h8 : evalMat z (rawTable 8) ∈ G4 z := by
    rw [show rawTable 8 = rawMul (rawTable 4) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h4 hs
  have h9 : evalMat z (rawTable 9) ∈ G4 z := by
    rw [show rawTable 9 = rawMul (rawTable 4) rawT by decide, eval_mul z hz, eval_T]
    exact (G4 z).mul_mem h4 ht
  have h10 : evalMat z (rawTable 10) ∈ G4 z := by
    rw [show rawTable 10 = rawMul (rawTable 5) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h5 hs
  have h11 : evalMat z (rawTable 11) ∈ G4 z := by
    rw [show rawTable 11 = rawMul (rawTable 6) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h6 hs
  have h12 : evalMat z (rawTable 12) ∈ G4 z := by
    rw [show rawTable 12 = rawMul (rawTable 7) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h7 hs
  have h13 : evalMat z (rawTable 13) ∈ G4 z := by
    rw [show rawTable 13 = rawMul (rawTable 7) rawT by decide, eval_mul z hz, eval_T]
    exact (G4 z).mul_mem h7 ht
  have h14 : evalMat z (rawTable 14) ∈ G4 z := by
    rw [show rawTable 14 = rawMul (rawTable 8) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h8 hs
  have h15 : evalMat z (rawTable 15) ∈ G4 z := by
    rw [show rawTable 15 = rawMul (rawTable 9) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h9 hs
  have h16 : evalMat z (rawTable 16) ∈ G4 z := by
    rw [show rawTable 16 = rawMul (rawTable 10) rawT by decide, eval_mul z hz, eval_T]
    exact (G4 z).mul_mem h10 ht
  have h17 : evalMat z (rawTable 17) ∈ G4 z := by
    rw [show rawTable 17 = rawMul (rawTable 11) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h11 hs
  have h18 : evalMat z (rawTable 18) ∈ G4 z := by
    rw [show rawTable 18 = rawMul (rawTable 12) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h12 hs
  have h19 : evalMat z (rawTable 19) ∈ G4 z := by
    rw [show rawTable 19 = rawMul (rawTable 13) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h13 hs
  have h20 : evalMat z (rawTable 20) ∈ G4 z := by
    rw [show rawTable 20 = rawMul (rawTable 14) rawT by decide, eval_mul z hz, eval_T]
    exact (G4 z).mul_mem h14 ht
  have h21 : evalMat z (rawTable 21) ∈ G4 z := by
    rw [show rawTable 21 = rawMul (rawTable 15) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h15 hs
  have h22 : evalMat z (rawTable 22) ∈ G4 z := by
    rw [show rawTable 22 = rawMul (rawTable 18) rawT by decide, eval_mul z hz, eval_T]
    exact (G4 z).mul_mem h18 ht
  have h23 : evalMat z (rawTable 23) ∈ G4 z := by
    rw [show rawTable 23 = rawMul (rawTable 19) rawS by decide, eval_mul z hz, eval_S]
    exact (G4 z).mul_mem h19 hs
  fin_cases i <;> assumption

private theorem rawTable_injective : Function.Injective rawTable := by
  intro i j
  exact (by decide : ∀ i j : Fin 24, rawTable i = rawTable j → i = j) i j

private theorem rawStepS (i : Fin 24) :
    rawMul (rawTable i) rawS = rawTable (stepS i) := by
  exact (by decide : ∀ i : Fin 24, rawMul (rawTable i) rawS = rawTable (stepS i)) i

private theorem rawStepT (i : Fin 24) :
    rawMul (rawTable i) rawT = rawTable (stepT i) := by
  exact (by decide : ∀ i : Fin 24, rawMul (rawTable i) rawT = rawTable (stepT i)) i

theorem rawInverse (i : Fin 24) :
    rawMul (rawTable i) (rawTable (inverseIndex i)) = rawOne ∧
    rawMul (rawTable (inverseIndex i)) (rawTable i) = rawOne := by
  exact (by decide : ∀ i : Fin 24,
    rawMul (rawTable i) (rawTable (inverseIndex i)) = rawOne ∧
    rawMul (rawTable (inverseIndex i)) (rawTable i) = rawOne) i

private theorem mem_rawTable (z : ℂ) (hz : Root z) (g : Mat) (hg : g ∈ G4 z) :
    ∃ i : Fin 24, evalMat z (rawTable i) = g := by
  induction hg using Submonoid.closure_induction_right with
  | one => exact ⟨0, by rw [show rawTable 0 = rawOne by decide, eval_one]⟩
  | mul_right x _ y hy ih =>
    obtain ⟨i, rfl⟩ := ih
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · refine ⟨stepS i, ?_⟩
      rw [← rawStepS, eval_mul z hz, eval_S]
    · refine ⟨stepT i, ?_⟩
      rw [← rawStepT, eval_mul z hz, eval_T]

def g4Equiv (z : ℂ) (hz : Root z) : Fin 24 ≃ G4 z :=
  Equiv.ofBijective (fun i => ⟨evalMat z (rawTable i), rawTable_mem z hz i⟩) (by
    constructor
    · intro i j h
      exact rawTable_injective (evalMat_injective z hz (congrArg Subtype.val h))
    · rintro ⟨g,hg⟩
      obtain ⟨i,hi⟩ := mem_rawTable z hz g hg
      exact ⟨i, Subtype.ext hi⟩)

theorem g4_inverse_exists (z : ℂ) (hz : Root z) (g : Mat) (hg : g ∈ G4 z) :
    ∃ h ∈ G4 z, g * h = 1 ∧ h * g = 1 := by
  obtain ⟨i,rfl⟩ := mem_rawTable z hz g hg
  refine ⟨evalMat z (rawTable (inverseIndex i)), rawTable_mem z hz _, ?_, ?_⟩
  · rw [← eval_mul z hz, (rawInverse i).1, eval_one]
  · rw [← eval_mul z hz, (rawInverse i).2, eval_one]

theorem g4_isUnit (z : ℂ) (hz : Root z) (g : Mat) (hg : g ∈ G4 z) : IsUnit g := by
  obtain ⟨h, _, hgh, hhg⟩ := g4_inverse_exists z hz g hg
  exact ⟨⟨g,h,hgh,hhg⟩, rfl⟩

theorem g4_inv_mem (z : ℂ) (hz : Root z) (g : Mat) (hg : g ∈ G4 z) :
    g⁻¹ ∈ G4 z := by
  obtain ⟨h, hh, hgh, _⟩ := g4_inverse_exists z hz g hg
  have hd := (Matrix.isUnit_iff_isUnit_det g).mp (g4_isUnit z hz g hg)
  have eq : g⁻¹ = h := by
    calc
      g⁻¹ = g⁻¹ * 1 := by simp
      _ = g⁻¹ * (g * h) := by rw [hgh]
      _ = h := by rw [← mul_assoc, Matrix.nonsing_inv_mul g hd, one_mul]
  rwa [eq]

private theorem s_cube (z : ℂ) (hz : Root z) : S z ^ 3 = 1 := by
  rw [← eval_S, pow_succ, pow_succ, pow_one, ← eval_mul z hz, ← eval_mul z hz]
  rw [show rawMul (rawMul rawS rawS) rawS = rawOne by decide, eval_one]

private theorem t_cube (z : ℂ) (hz : Root z) : T z ^ 3 = 1 := by
  rw [← eval_T, pow_succ, pow_succ, pow_one, ← eval_mul z hz, ← eval_mul z hz]
  rw [show rawMul (rawMul rawT rawT) rawT = rawOne by decide, eval_one]

theorem groupFacts (z : ℂ) (hz : Root z) : GroupFacts z := by
  have hz1 : z ≠ 1 := by
    intro h
    subst z
    norm_num [Root] at hz
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    norm_num [Root] at hz
  refine ⟨Finite.of_equiv (Fin 24) (g4Equiv z hz), ?_, g4_isUnit z hz,
    s_cube z hz, t_cube z hz, ?_, ?_, hz1, ?_, ?_, ?_⟩
  · simpa using (Nat.card_congr (g4Equiv z hz)).symm
  · simp [S, Matrix.det_fin_two]
  · simp [T, Matrix.det_fin_two]
  · simp [S, Matrix.det_fin_two, Matrix.sub_apply]
  · simp [T, Matrix.det_fin_two, Matrix.sub_apply]
  · simp [S, T, Matrix.det_fin_two]
    -- Reduce the determinant modulo the cyclotomic relation.
    unfold Root at hz
    intro h
    have h' : z ^ 2 = 0 := by linear_combination (1/2 : ℂ) * h + (z/2) * hz
    exact (pow_ne_zero 2 hz0) h'

#print axioms groupFacts
#print axioms g4_inverse_exists
#print axioms g4_isUnit
#print axioms g4_inv_mem
end Stump
