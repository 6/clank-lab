import Obstruction
import Records
import Recurring

namespace BlackBox
open Separation Function Finset
open scoped Classical
noncomputable section

/-- Input, program, advice, coins and work state, in that order. -/
abbrev Binary := ∀ k : ℕ, Word → Word → Word → Word → Word → Command k
def reader (U : Binary) : Decoder := fun k a => U k (render a)

variable {k : ℕ}

structure Text where
  program : Word
  advice : Word
  tape : Word

def Text.base (d : Text) := 2*(d.program.length+d.advice.length+d.tape.length)+3

def load (d : Text) (T : ℕ) : Packet :=
  ⟨d.program,d.advice,d.tape,List.replicate (T-d.base) false⟩

theorem exact_clock (d : Text) {T : ℕ} (h : d.base ≤ T) : (load d T).clock = T := by
  simp only [Packet.clock,load,List.length_replicate]
  unfold Text.base at *
  omega

def solves (U : Binary) (O : Language) (i : Idx k) (d : Text) (T : ℕ) :=
  ∃ v, runTape (U k (render (shape i)) d.program d.advice d.tape) O T T [] = some v ∧
    Sol (fun _ => false) (readSource (shape i) O) v

theorem boolean (U : Binary) :
    ∃ O : Language, (∀ k (i : Idx k), EOL O (shape i) ∧ Three O (shape i) ∧
      (render (shape i)).length = inputSize k) ∧
    ∀ A D : ℕ, ∃ r : ℕ, ∀ k ≥ r,
      ∀ (C K : Type) [Fintype C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (p : C → K), (∀ c, 0 ≤ p c) → (∑ c, p c) = 1 →
        ∀ (d : C → Text) (T : C → ℕ), (∀ c, (d c).base ≤ T c) →
          (∀ c, T c ≤ budget A D k) →
        ∃ i : Idx k, chance p (fun c => solves U O i (d c) (T c)) <
          1 / ((budget A D k : K) + 1) := by
  obtain ⟨O,⟨w,rfl⟩,h⟩ := randomized (reader U)
  refine ⟨_,fun _ i => ⟨(hard w i).1,(hard w i).2,rendered i⟩,fun A D => ?_⟩
  obtain ⟨r,hr⟩ := h A D
  refine ⟨r,?_⟩
  intro k hk C K _ _ _ _ p hp hm d T hd ht
  obtain ⟨i,hi⟩ := hr k hk C K p hp hm (fun c => load (d c) (T c))
    (fun c => by rw [exact_clock _ (hd c)]; exact ht c)
  have e (c : C) : accepts (reader U) (language (book w)) (shape i) (load (d c) (T c)) ↔
      solves U (language (book w)) i (d c) (T c) := by
    unfold accepts
    rw [exact_clock _ (hd c)]
    rfl
  exact ⟨i,by simpa only [e] using hi⟩

/-- Loss from truncating a finite tape distribution. -/
theorem truncate_time {C K : Type} [Fintype C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : C → K) (hp : ∀ c, 0 ≤ p c) (time : C → K) (ht : ∀ c, 0 ≤ time c)
    (good timed : C → Prop) (B ε : K) (hb : 0 < B)
    (hs : ε ≤ chance p good) (he : ∑ c, p c * time c ≤ B * (ε/2))
    (h : ∀ c, good c → time c ≤ B → timed c) :
    ε/2 ≤ chance p timed := by
  have hi (c : C) :
      B*(if good c then p c else 0) ≤ B*(if timed c then p c else 0) + p c * time c := by
    have hn := mul_nonneg (hp c) (ht c)
    have hu := mul_nonneg hb.le (hp c)
    by_cases hg : good c
    · by_cases hx : timed c
      · simp only [hg,hx,↓reduceIte]; linarith
      · have hl : B < time c := lt_of_not_ge fun e => hx (h c hg e)
        simp only [hg,hx,↓reduceIte]; nlinarith [hp c]
    · split_ifs <;> linarith
  have ha := Finset.sum_le_sum (s:=univ) (fun c _ => hi c)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at ha
  unfold chance at *
  apply le_of_mul_le_mul_left _ hb
  nlinarith

#print axioms boolean
#print axioms truncate_time
end
end BlackBox
