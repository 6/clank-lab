/- The nilpotent field of Width.Inputs over an arbitrary field. -/
import Top
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace Width
namespace Square

variable {K : Type} [Field K]

private def squarePoly : Poly K := .mul (.var 0) (.var 0)

private def upper (a b d : K) : Mat K 2 := fun i j =>
  if i = 0 then (if j = 0 then a else b) else (if j = 0 then 0 else d)

private def e12 : Mat K 2 := upper 0 1 0

private theorem sum_two (f : Fin 2 → K) : sum f = f 0 + f 1 := by
  change (0 + f 0) + f 1 = f 0 + f 1
  rw [zero_add]

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  simp only [Fin.ext_iff]
  change i.val = 0 ∨ i.val = 1
  omega

private theorem upper_square (a b d : K) :
    prod (upper a b d) (upper a b d) = upper (a * a) (a * b + b * d) (d * d) := by
  funext i j
  rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl <;>
    simp [prod, sum_two, upper]

private theorem e12_span : Span squarePoly (e12 : Mat K 2) := by
  -- Diagonal entries (1, 1) give twice E12 as a difference of squares.
  -- Diagonal entries (1, 0) give E12 itself in every characteristic.
  let B (t : Fin 2) : Mat K 2 := upper 1 (if t = 0 then 1 else 0) 0
  refine ⟨2, (fun t => prod (B t) (B t)), (fun t => if t = 0 then 1 else -1),
    (fun t => ⟨fun _ => B t, rfl⟩), ?_⟩
  intro i j
  rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl <;>
    simp [sum_two, B, upper_square, e12, upper]

private theorem no_scaled_square (B : Mat K 2) (c : K)
    (h : ∀ i j, c * prod B B i j = e12 i j) : False := by
  have commute : prod B e12 = prod e12 B := by
    funext i j
    simp only [prod, sum_two]
    rw [← h 0 j, ← h 1 j, ← h i 0, ← h i 1]
    simp only [prod, sum_two]
    ring
  have lower_zero : B 1 0 = 0 := by
    have entry := congrFun (congrFun commute 0) 0
    simpa [prod, sum_two, e12, upper] using entry.symm
  have diagonal_eq : B 0 0 = B 1 1 := by
    have entry := congrFun (congrFun commute 0) 1
    simpa [prod, sum_two, e12, upper] using entry
  have c_ne : c ≠ 0 := by
    intro hc
    simpa [hc, e12, upper] using h 0 1
  have diagonal_sq : c * (B 0 0 * B 0 0) = 0 := by
    simpa [prod, sum_two, e12, upper, lower_zero] using h 0 0
  have first_zero : B 0 0 = 0 := by
    have hsq := (mul_eq_zero.mp diagonal_sq).resolve_left c_ne
    exact (mul_eq_zero.mp hsq).elim id id
  have second_zero : B 1 1 = 0 := diagonal_eq.symm.trans first_zero
  simpa [prod, sum_two, e12, upper, first_zero, second_zero] using h 0 1

private theorem e12_not_can : ¬ Can squarePoly (e12 : Mat K 2) 1 := by
  rintro ⟨r, hr, A, c, hA, hsum⟩
  have hcases : r = 0 ∨ r = 1 := by omega
  rcases hcases with rfl | rfl
  · have h := hsum 0 1
    change (1 : K) = 0 at h
    exact one_ne_zero h
  · obtain ⟨x, hx⟩ := hA 0
    have heval : prod (x 0) (x 0) = A 0 := hx
    apply no_scaled_square (x 0) (c 0)
    intro i j
    rw [heval]
    have h := hsum i j
    change e12 i j = 0 + c 0 * A 0 i j at h
    simpa only [zero_add] using h.symm

end Square

theorem square_nilpotent {K : Type} [Field K] {n : Nat} (hn : n = 2) :
    ∃ T : Mat K n, Span (.mul (.var 0) (.var 0)) T ∧
      ¬ Can (.mul (.var 0) (.var 0)) T 1 := by
  subst n
  exact ⟨Square.e12, Square.e12_span, Square.e12_not_can⟩

#print axioms square_nilpotent
end Width
