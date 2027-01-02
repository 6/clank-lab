import Capacity
namespace BlackBox
open Separation Function Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

structure Trial where
  program : List Word
  advice : Word
  coins : Word
  steps : ℕ

def Trial.text (d : Trial) : Text := ⟨fields d.program,d.advice,d.coins⟩
def Trial.cost (d : Trial) :=
  (fields d.program).length + d.advice.length + d.coins.length + d.steps

def winsTM (O : Language) (i : Idx k) (d : Trial) :=
  ∃ v, ordinary d.program O d.steps (startState (render (shape i)) d.advice d.coins) = some v ∧
    Sol (fun _ => false) (readSource (shape i) O) v

lemma enlarged (A D k : ℕ) :
    inputSize k + 3 * budget A D k + 3 ≤ budget (3*A+4) (D+1) k := by
  unfold budget
  have h := Nat.one_le_pow D _ (show 0 < inputSize k + 1 by omega)
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_right (inputSize k) h, Nat.zero_le (A*(inputSize k+1)^D*inputSize k)]

theorem transfer (O : Language) (i : Idx k) (t : Trial) (B T : ℕ)
    (hb : t.cost ≤ B) (ht : inputSize k + 3*B + 3 ≤ T) (h : winsTM O i t) :
    solves standard O i t.text T := by
  obtain ⟨v,hv,hs⟩ := h
  refine ⟨v,?_,hs⟩
  unfold Trial.cost at hb
  rw [show t.text = ⟨fields t.program,t.advice,t.coins⟩ from rfl]
  dsimp only
  rw [run_standard _ _ _ _ _ _ _ _ _ (Or.inr ⟨rfl,rfl⟩)]
  exact simulate _ _ T t.steps _ (inputSize k + B) _ _
    (fits_init _ _ _ _ (by rw [rendered]; omega) (by omega) (by omega))
    (by omega) (by omega) hv

/-- The oracle here is before the program, with only ordinary steps charged. -/
theorem fixed :
    ∃ O : Language, (∀ k (i : Idx k), EOL O (shape i) ∧ Three O (shape i) ∧
      (render (shape i)).length = inputSize k) ∧
    ∀ A D : ℕ, ∃ r : ℕ, ∀ k ≥ r,
      ∀ (C K : Type) [Fintype C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (p : C → K), (∀ c, 0 ≤ p c) → (∑ c, p c) = 1 →
        ∀ d : C → Trial, (∀ c, (d c).cost ≤ budget A D k) →
        ∃ i : Idx k, chance p (fun c => winsTM O i (d c)) <
          1 / ((budget A D k : K) + 1) := by
  obtain ⟨O,ho,h⟩ := boolean standard
  refine ⟨O,ho,fun A D => ?_⟩
  obtain ⟨l,hl⟩ := h (3*A+4) (D+1)
  refine ⟨l,?_⟩
  intro k hk C K _ _ _ _ p hp hm d hd
  have he := enlarged A D k
  let T := budget (3*A+4) (D+1) k
  obtain ⟨i,hi⟩ := hl k hk C K p hp hm (fun c => (d c).text) (fun _ => T)
    (by intro c; have hc := hd c; unfold Trial.cost at hc; unfold Text.base Trial.text T; dsimp; omega)
    (fun _ => le_rfl)
  refine ⟨i,lt_of_le_of_lt ?_ (lt_of_lt_of_le hi ?_)⟩
  · apply sum_le_sum
    intro c _
    by_cases e : winsTM O i (d c)
    · simp only [e,transfer _ _ _ _ T (hd c) he e, ↓reduceIte,le_refl]
    · simp [e]
      split <;> simp [hp]
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
    exact_mod_cast Nat.succ_le_succ (show budget A D k ≤ budget (3*A+4) (D+1) k by omega)

#print axioms transfer
#print axioms fixed
end
end BlackBox
