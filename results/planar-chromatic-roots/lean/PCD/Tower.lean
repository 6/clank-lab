import PCD.Caps
import PCD.RightMatrix
import PCD.Inequality
import PCD.Positivity

/-! # Towers of rings, and planar graphs with negative chromatic values -/

namespace PCD

open Finset Matrix

/-- `N` layers around `K`. -/
def tower {m : ℕ} (L : Layer m) (nr : Fin 4 → Fin 4 ⊕ Fin m) (K : Cfg) : ℕ → Cfg
  | 0 => K
  | N + 1 => (tower L nr K N).step L nr

theorem tower_state {m : ℕ} {L : Layer m} {nr : Fin 4 → Fin 4 ⊕ Fin m} {q : ℕ}
    {M : Matrix (Fin 3) (Fin 3) ℤ} (hM : LayerMatrix L nr q M) {K : Cfg} {s : Fin 3 → ℤ}
    (hs : HasState K q s) : ∀ N, HasState (tower L nr K N) q ((M ^ N).mulVec s)
  | 0 => by simpa [tower] using hs
  | N + 1 => by
    have := step_state hM (tower_state hM hs N)
    rw [mulVec_mulVec, ← pow_succ'] at this
    exact this

theorem tower_drawn {m : ℕ} {L : Layer m} {nr : Fin 4 → Fin 4 ⊕ Fin m} (hL : L.Good)
    (hc : Closing L nr) {K : Cfg} (h : ∃ p, Drawn K p L.rimPos L.sides) :
    ∀ N, ∃ p, Drawn (tower L nr K N) p L.rimPos L.sides
  | 0 => h
  | N + 1 => by
    obtain ⟨p, hp⟩ := tower_drawn hL hc h N
    exact ⟨_, step_drawn hL hc hp⟩

/-- An outer cap that fits the drawing of a layer. -/
structure Fits {m : ℕ} (L : Layer m) (O : Layer 1) (o : Fin 3) : Prop where
  good : O.Good
  cap : IsCap O o
  rim : O.rimPos = L.rimPos
  sides : O.sides = L.sides

lemma CC_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (i j : Fin 3) :
    f (CC x i j) = CC (f x) i j := by
  fin_cases i <;> fin_cases j <;> simp [CC, map_ofNat]

lemma BB_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i j : Fin 3) :
    f (BB R i j) = BB S i j := by
  fin_cases i <;> fin_cases j <;> simp [BB, map_ofNat]

/-- A family of matrices given by the same formula over every commutative ring. -/
structure Family (F : ∀ (R : Type) [CommRing R], R → Matrix (Fin 3) (Fin 3) R) : Prop where
  map : ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (x : R) (i j : Fin 3),
    f (F R x i j) = F S (f x) i j

lemma val_map {F : ∀ (R : Type) [CommRing R], R → Matrix (Fin 3) (Fin 3) R} (hF : Family F)
    {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (N : ℕ) (o b : Fin 3) :
    f ((CC x * F R x ^ N * BB R) o b) = (CC (f x) * F S (f x) ^ N * BB S) o b := by
  have h1 : f.mapMatrix (CC x) = CC (f x) := by ext i j; exact CC_map f x i j
  have h2 : f.mapMatrix (F R x) = F S (f x) := by ext i j; exact hF.map R S f x i j
  have h3 : f.mapMatrix (BB R) = BB S := by ext i j; exact BB_map f i j
  have : f.mapMatrix (CC x * F R x ^ N * BB R) = CC (f x) * F S (f x) ^ N * BB S := by
    rw [map_mul, map_mul, map_pow, h1, h2, h3]
  rw [← this]; rfl

/-- Every entry of `CC x * M x ^ N * BB` is a chromatic value of a planar graph, drawn with
straight edges. -/
theorem exists_graph {m : ℕ} {L : Layer m} {nr : Fin 4 → Fin 4 ⊕ Fin m} (hL : L.Good)
    (hc : Closing L nr) {F : ∀ (R : Type) [CommRing R], R → Matrix (Fin 3) (Fin 3) R}
    (hF : Family F) (hM : ∀ q : ℕ, LayerMatrix L nr q (F ℤ (q : ℤ)))
    (hb : ∀ b, BaseGood b L.rimPos L.sides) (hO : ∀ o, ∃ O, Fits L O o) (N : ℕ) (o b : Fin 3) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (p : V → Plane) (P : Polynomial ℝ),
      Straight G p ∧ IsChromaticPolynomial G P ∧
        ∀ x : ℝ, P.eval x = (CC x * F ℝ x ^ N * BB ℝ) o b := by
  obtain ⟨O, hO⟩ := hO o
  obtain ⟨p, hp⟩ := tower_drawn hL hc ⟨_, base_drawn (hb b)⟩ N
  refine ⟨_, inferInstance, (tower L nr (base b) N).glue O, gp O p,
    (CC (Polynomial.X : Polynomial ℝ) * F (Polynomial ℝ) Polynomial.X ^ N * BB (Polynomial ℝ)) o b,
    glue_straight hO.good (by rw [hO.rim, hO.sides]; exact hp), ?_, ?_⟩
  · intro q
    have h1 := cap_count hO.cap (tower_state (hM q) (base_state b q) N)
    have h2 : (Nat.card (((tower L nr (base b) N).glue O).Coloring (Fin q)) : ℤ)
        = (CC (q : ℤ) * F ℤ (q : ℤ) ^ N * BB ℤ) o b := by
      rw [h1, Matrix.mul_assoc, Matrix.mul_apply]
      rfl
    have h3 := val_map hF (Polynomial.evalRingHom (q : ℝ)) Polynomial.X N o b
    have h4 := val_map hF (Int.castRingHom ℝ) (q : ℤ) N o b
    rw [← h2] at h4
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X] at h3
    rw [h3]
    simpa using h4.symm
  · intro x
    have h3 := val_map hF (Polynomial.evalRingHom x) Polynomial.X N o b
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_X] using h3

/-! ### The two rings fit -/

/-- Outer caps for the left ring. -/
def OL (o : Fin 3) : Layer 1 where
  eo i _ := capEo o i
  en _ _ := false
  rimPos := LL.rimPos
  pos := ![if o = 1 then (0, 81) else (81, 0)]
  sides := LL.sides

/-- Outer caps for the right ring. -/
def OR (o : Fin 3) : Layer 1 where
  eo i _ := capEo o i
  en _ _ := false
  rimPos := LR.rimPos
  pos := ![if o = 1 then (0, 10) else (10, 0)]
  sides := LR.sides

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem OL_fits (o : Fin 3) : Fits LL (OL o) o where
  good := by
    constructor <;> revert o <;> decide +kernel
  cap := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rim := rfl
  sides := rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem OR_fits (o : Fin 3) : Fits LR (OR o) o where
  good := by
    constructor <;> revert o <;> decide +kernel
  cap := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rim := rfl
  sides := rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem baseL (b : Fin 3) : BaseGood b LL.rimPos LL.sides := by
  constructor <;> revert b <;> decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem baseR (b : Fin 3) : BaseGood b LR.rimPos LR.sides := by
  constructor <;> revert b <;> decide +kernel

theorem ML_family : Family (fun R _ x => ML x) where
  map R S _ _ f x i j := by fin_cases i <;> fin_cases j <;> simp [ML, map_ofNat]

theorem MR_family : Family (fun R _ x => MR x) where
  map R S _ _ f x i j := by fin_cases i <;> fin_cases j <;> simp [MR, map_ofNat]

theorem graphL (N : ℕ) (o b : Fin 3) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (p : V → Plane) (P : Polynomial ℝ),
      Straight G p ∧ IsChromaticPolynomial G P ∧
        ∀ x : ℝ, P.eval x = (CC x * ML x ^ N * BB ℝ) o b :=
  exists_graph LL_good LL_closing ML_family LL_matrix baseL (fun o => ⟨_, OL_fits o⟩) N o b

theorem graphR (N : ℕ) (o b : Fin 3) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (p : V → Plane) (P : Polynomial ℝ),
      Straight G p ∧ IsChromaticPolynomial G P ∧
        ∀ x : ℝ, P.eval x = (CC x * MR x ^ N * BB ℝ) o b :=
  exists_graph LR_good LR_closing MR_family LR_matrix baseR (fun o => ⟨_, OR_fits o⟩) N o b

/-! ### Negative values -/

/-- Some planar graph, drawn with straight edges, has a negative chromatic value at `x`. -/
def Neg (x : ℝ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (p : V → Plane) (P : Polynomial ℝ),
    Straight G p ∧ IsChromaticPolynomial G P ∧ P.eval x < 0

lemma CC_det {x : ℝ} (hx : 3 < x) : IsUnit (CC x).det := by
  have e : (CC x).det = x^3 * (x - 1)^4 * (x - 2)^2 * (x^2 - 3*x + 1) := by
    simp [CC, Matrix.det_fin_three]; ring
  rw [e]
  have h1 : 0 < x^2 - 3*x + 1 := by nlinarith
  have h2 : 0 < x - 1 := by linarith
  have h3 : 0 < x - 2 := by linarith
  have h4 : 0 < x := by linarith
  exact (by positivity : x^3 * (x - 1)^4 * (x - 2)^2 * (x^2 - 3*x + 1) ≠ 0).isUnit

lemma BB_det : IsUnit (BB ℝ).det := by
  have : (BB ℝ).det = 1 := by simp [BB, Matrix.det_fin_three]
  rw [this]; exact isUnit_one

/-- The contradiction argument for a `3 × 3` matrix with characteristic polynomial
`λ^3 - A λ^2 + B λ - C`, `C > 0`. -/
theorem exists_real_root {x : ℝ} (hx : 3 < x) {M : Matrix (Fin 3) (Fin 3) ℝ} {A B C : ℝ}
    (hC : 0 < C)
    (hp : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - M.map (algebraMap ℝ ℂ)).det
      = z^3 - A * z^2 + B * z - C)
    (hpr : ∀ s : ℝ, (s • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det = s^3 - A * s^2 + B * s - C)
    (h : ∀ N i j, 0 ≤ (CC x * M ^ N * BB ℝ) i j) :
    ∃ s : ℝ, 0 ≤ s ∧ C ≤ s^3 ∧ s^3 - A * s^2 + B * s - C = 0 := by
  obtain ⟨z, hz, hzC⟩ := big_root A B C hC
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzC; linarith
  rw [← hp] at hz
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
  obtain ⟨s, hs, hd⟩ := exists_real_eigenvalue_ge (CC_det hx) BB_det h hz0 hv hMv.symm
  rw [hpr] at hd
  exact ⟨s, (norm_nonneg z).trans hs, hzC.trans (pow_le_pow_left₀ (norm_nonneg z) hs 3), hd⟩

theorem neg_left {x : ℝ} (h0 : 3 < x) (h1 : x < (5 + √5) / 2) : Neg x := by
  by_contra hcon
  have h : ∀ N i j, 0 ≤ (CC x * ML x ^ N * BB ℝ) i j := by
    intro N i j
    obtain ⟨V, hV, G, p, P, hG, hP, he⟩ := graphL N i j
    by_contra hlt
    exact hcon ⟨V, hV, G, p, P, hG, hP, by rw [he]; exact not_le.1 hlt⟩
  obtain ⟨s, hs, hsC, hr⟩ := exists_real_root h0 (M := ML x) (A := x - 3) (B := x - 3)
    (C := (x - 3) * (x - 2)) (mul_pos (by linarith) (by linarith))
    (by intro z; simp [ML, Matrix.det_fin_three, Matrix.one_apply]; ring)
    (by intro z; simp [ML, Matrix.det_fin_three, Matrix.one_apply]; ring) h
  exact no_root_left h0 h1 hs hsC hr

lemma MR_charpoly {R : Type*} [CommRing R] (x s : R) :
    (s • (1 : Matrix (Fin 3) (Fin 3) R) - MR x).det
      = s^3 - cA x * s^2 + cB x * s - cC x := by
  simp [MR, cA, cB, cC, Matrix.det_fin_three, Matrix.one_apply]; ring

theorem neg_right {x : ℝ} (h0 : (5 + √5) / 2 < x) (h1 : x ≤ 3.622) : Neg x := by
  have hx := (key_ineq h0 h1).2
  by_contra hcon
  have h : ∀ N i j, 0 ≤ (CC x * MR x ^ N * BB ℝ) i j := by
    intro N i j
    obtain ⟨V, hV, G, p, P, hG, hP, he⟩ := graphR N i j
    by_contra hlt
    exact hcon ⟨V, hV, G, p, P, hG, hP, by rw [he]; exact not_le.1 hlt⟩
  obtain ⟨s, hs, hsC, hr⟩ := exists_real_root (by linarith) (M := MR x) (A := cA x) (B := cB x)
    (C := cC x) (cC_pos hx h1)
    (by
      intro z
      have e : (MR x).map (algebraMap ℝ ℂ) = MR (x : ℂ) := by
        ext i j; exact MR_family.map ℝ ℂ (algebraMap ℝ ℂ) x i j
      rw [e, MR_charpoly]
      simp [cA, cB, cC])
    (MR_charpoly x) h
  exact no_root_right h0 h1 hs hsC hr

end PCD
