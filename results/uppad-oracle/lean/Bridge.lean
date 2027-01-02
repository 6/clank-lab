import Gates

namespace BlackBox
open Separation Function
open scoped Classical
noncomputable section

/-- A transition is any function of the visible syntax, a binary string
(program, advice, coins and padding), and a configuration number. Neither
the language nor any solution selector is given to this function. -/
inductive Op (k : ℕ)
  | finish (answer : Option (Wire k))
  | move (s : ℕ)
  | probe (x : Word) (next : Bool → ℕ)
  | solve {w : ℕ} (P S : Net w) (next : Fin (w+1) → ℕ)

abbrev Processor := ∀ k, Schema k → Word → ℕ → Op k
variable {k : ℕ}

/-- Malformed calls are represented by finish none. A target with
incorrect start pointers or other than one solution aborts this run. -/
def play (F : ℕ → Op k) (O : Language) (T : ℕ) : ℕ → ℕ → Option (Wire k)
  | 0, _ => none
  | r+1, s => match F s with
    | .finish a => a
    | .move u => play F O T r u
    | .probe x f => play F O T r (f (O x))
    | .solve P S f =>
      if P.gates.length ≤ T ∧ S.gates.length ≤ T then
        let a := fun v => (P.val O v,S.val O v)
        if h : Valid a then play F O T r (f h.2.2.choose) else none
      else none

def translate (T : ℕ) : Op k → Action (Vertex k)
  | .finish a => .stop (a.map (wire k).symm)
  | .move s => .ask [] (fun _ => s)
  | .probe x f => .ask x f
  | .solve P S f =>
    if P.gates.length ≤ T ∧ S.gates.length ≤ T then .call P.lower S.lower f
    else .stop none

theorem play_correct (F : ℕ → Op k) (O : Language) (T r s : ℕ) :
    execute (translate T ∘ F) O (T+1) r s =
      (play F O T r s).map (wire k).symm := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    rw [execute,play,Function.comp_apply]
    cases F s with
    | finish => rfl
    | move | probe => exact ih _
    | solve P S f =>
      by_cases e : P.gates.length ≤ T ∧ S.gates.length ≤ T
      · simp only [translate,and_self,e,↓reduceIte,lower_correct _ _ _ _ e.1,lower_correct _ _ _ _ e.2]
        split <;> first | exact ih _ | rfl
      · simp only [translate,e,↓reduceIte]; rfl

def interpret (U : Processor) : Interpreter := fun k x i =>
  let d := invFun code x
  ⟨translate d.length ∘ U k (shape i) d, d.length, d.length+1⟩

def success (U : Processor) (O : Language) (a : Schema k) (d : Word) :=
  ∃ v, play (U k a d) O d.length d.length 0 = some v ∧
    Sol (fun _ => false) (readSource a O) v

theorem ok_iff (U : Processor) (O : Language) (i : Idx k) (d : Word) :
    (interpret U k (code d) i).ok O i ↔ success U O (shape i) d := by
  simp only [Raw.ok,interpret,leftInverse_invFun code_inj d,play_correct,success,decoded]
  cases play (U k (shape i) d) O d.length d.length 0 <;> simp

def budget (A D k : ℕ) := A*(inputSize k+1)^D

lemma envelope (A D : ℕ) :
    ∃ E F : ℕ, ∀ k, 5*(budget A D k + 1)^2 ≤ E*(k+1)^F := by
  refine ⟨5*(A*4000^D+1)^2,3*D*2,fun k => ?_⟩
  have h : budget A D k ≤ A*4000^D*(k+1)^(3*D) := by
    rw [pow_mul,mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cubic k) D)
  have h' : budget A D k + 1 ≤ (A*4000^D+1)*(k+1)^(3*D) := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add h (Nat.one_le_pow _ _ (by omega))
  rw [pow_mul,mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' 2)

/-- One fixed language for a binary program interface. The particular
mixture, including advice, is chosen after the language and before i. -/
theorem programs (U : Processor) :
    ∃ O : Language, (∃ w, O = language (book w)) ∧
    ∀ A D : ℕ, ∃ r : ℕ, ∀ k ≥ r,
      ∀ (C K : Type) [Fintype C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (p : C → K), (∀ c, 0 ≤ p c) → (∑ c, p c) = 1 →
        ∀ d : C → Word, (∀ c, (d c).length ≤ budget A D k) →
        ∃ i : Idx k, chance p (fun c => success U O (shape i) (d c)) <
          1 / ((budget A D k : K) + 1) := by
  obtain ⟨O,ho,h⟩ := polynomial (interpret U)
  refine ⟨O,ho,fun A D => ?_⟩
  obtain ⟨E,F,he⟩ := envelope A D
  obtain ⟨r,hr⟩ := h E F
  refine ⟨r,?_⟩
  intro k hk C K _ _ _ _ p hp hm d hd
  have hb : budget A D k + 1 ≤ E*(k+1)^F := by nlinarith [he k]
  have hs (c : C) : code (d c) < 2^(E*(k+1)^F) :=
    (Nat.lt_of_succ_lt (short (d c))).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.succ_le_succ (hd c)).trans hb))
  have hc (c : C) (i : Idx k) :
      (interpret U k (code (d c)) i).charge ≤ E*(k+1)^F := by
    simp only [interpret,leftInverse_invFun code_inj (d c),Raw.charge]
    nlinarith [he k,hd c,Nat.mul_le_mul (hd c) (hd c)]
  obtain ⟨i,hi⟩ := hr k hk C K p hp hm (code ∘ d) hs hc
  simp only [Function.comp_apply,ok_iff] at hi
  refine ⟨i,hi.trans_le ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
  exact_mod_cast Nat.succ_le_succ (Nat.le_of_succ_le hb)

#print axioms play_correct
#print axioms ok_iff
#print axioms programs
end
end BlackBox
