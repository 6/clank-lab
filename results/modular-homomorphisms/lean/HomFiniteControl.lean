import HomOperational
import Mathlib.Data.Fintype.EquivFin

namespace HomHardness

def Instruction.map (s : S → S') (t : T → T') : Instruction S T → Instruction S' T'
  | .push k b q => .push (t k) b (s q)
  | .pop k q₀ q₁ q₂ => .pop (t k) (s q₀) (s q₁) (s q₂)
  | .ask k q => .ask (t k) (s q)
  | .halt k => .halt (t k)

abbrev Program (S T : Type) := S → Instruction S T

def Program.run [DecidableEq T] (P : Program S T) (o : Word → Option ℕ) :
    ℕ → S → (T → Word) → Option Word
  | 0, _, _ => none
  | f + 1, pc, t => match P pc with
    | .halt k => some (t k)
    | .push k b q => P.run o f q (Function.update t k (b :: t k))
    | .pop k q₀ q₁ q₂ => match t k with
      | [] => P.run o f q₀ t
      | b :: bs => P.run o f (if b then q₂ else q₁) (Function.update t k bs)
    | .ask k q => (o (t k)).bind fun n => P.run o f q (Function.update t k (unary n))

theorem Program.run_mono [DecidableEq T] (P : Program S T) (o : Word → Option ℕ)
    (f g : ℕ) (pc : S) (t : T → Word) (out : Word) (h : P.run o f pc t = some out) :
    P.run o (f + g) pc t = some out := by
  induction f generalizing pc t with
  | zero => simp [Program.run] at h
  | succ f ih =>
    rw [Nat.succ_add, Program.run]
    cases hp : P pc with
    | halt k => simpa [Program.run, hp] using h
    | push k b q =>
      simp only [Program.run, hp] at h
      exact ih _ _ h
    | pop k q₀ q₁ q₂ =>
      cases ht : t k with
      | nil =>
        simp only [Program.run, hp, ht] at h
        simpa only [ht] using ih _ _ h
      | cons b bs =>
        simp only [Program.run, hp, ht] at h
        simpa only [ht] using ih _ _ h
    | ask k q =>
      cases ho : o (t k) with
      | none => simp [Program.run, hp, ho] at h
      | some n =>
        simp only [Program.run, hp, ho, Option.bind_some] at h
        simpa only [ho, Option.bind_some] using ih _ _ h

noncomputable def indexAtZero {S : Type} [Fintype S] (s₀ : S) :
    S ≃ Fin (Fintype.card S - 1 + 1) :=
  let e : S ≃ Fin (Fintype.card S - 1 + 1) := Fintype.equivFinOfCardEq (by
    have h := Fintype.card_pos_iff.mpr (show Nonempty S from ⟨s₀⟩)
    omega)
  e.trans (Equiv.swap (e s₀) 0)

@[simp] theorem indexAtZero_apply {S : Type} [Fintype S] (s₀ : S) :
    indexAtZero s₀ s₀ = 0 := by simp [indexAtZero]

noncomputable def Program.lower [Fintype S] [Fintype T]
    (P : Program S T) (s₀ : S) (t₀ : T) : Machine where
  states := Fintype.card S - 1
  tapes := Fintype.card T - 1
  program q := (P ((indexAtZero s₀).symm q)).map (indexAtZero s₀) (indexAtZero t₀)

theorem update_relabel [DecidableEq T] [DecidableEq T'] (e : T ≃ T')
    (t : T → Word) (k : T) (w : Word) :
    Function.update (t ∘ e.symm) (e k) w = (Function.update t k w) ∘ e.symm := by
  funext i
  by_cases h : e.symm i = k
  · have hi : i = e k := by simpa using congrArg e h
    subst i
    simp only [Function.comp_apply, Function.update_self]
    rw [e.symm_apply_apply]
    simp
  · have hi : i ≠ e k := by intro he; apply h; simp [he]
    simp [Function.comp_def, Function.update_of_ne, h, hi]

theorem Program.lower_run [Fintype S] [Fintype T] [DecidableEq T]
    (P : Program S T) (s₀ : S) (t₀ : T) (o : Word → Option ℕ)
    (f : ℕ) (pc : S) (t : T → Word) :
    (P.lower s₀ t₀).run o f (indexAtZero s₀ pc) (t ∘ (indexAtZero t₀).symm) =
      P.run o f pc t := by
  induction f generalizing pc t with
  | zero => rfl
  | succ f ih =>
    rw [Machine.run]
    simp only [Program.lower, Equiv.symm_apply_apply]
    cases hp : P pc with
    | halt k => simp [Instruction.map, Program.run, hp]
    | push k b q =>
      have hi := ih q (Function.update t k (b :: t k))
      rw [← update_relabel (indexAtZero t₀) t k _] at hi
      simpa [Instruction.map, Program.run, hp] using hi
    | pop k q₀ q₁ q₂ =>
      cases ht : t k with
      | nil => simpa [Instruction.map, Program.run, hp, Function.comp_def, ht] using ih q₀ t
      | cons b bs =>
        cases b
        · have hi := ih q₁ (Function.update t k bs)
          rw [← update_relabel (indexAtZero t₀) t k _] at hi
          simpa [Instruction.map, Program.run, hp, ht] using hi
        · have hi := ih q₂ (Function.update t k bs)
          rw [← update_relabel (indexAtZero t₀) t k _] at hi
          simpa [Instruction.map, Program.run, hp, ht] using hi
    | ask k q =>
      cases ho : o (t k) with
      | none => simp [Instruction.map, Program.run, hp, Function.comp_def, ho]
      | some n =>
        have hi := ih q (Function.update t k (unary n))
        rw [← update_relabel (indexAtZero t₀) t k _] at hi
        simpa [Instruction.map, Program.run, hp, ho] using hi

end HomHardness

#print axioms HomHardness.Program.lower_run
