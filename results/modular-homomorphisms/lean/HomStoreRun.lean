import HomTapeMacros

namespace HomHardness

/-- The same literal interpreter, exposing the final tape configuration. -/
def Machine.runStore (M : Machine) (o : Word → Option ℕ) :
    ℕ → Fin (M.states + 1) → (Fin (M.tapes + 1) → Word) →
      Option (Fin (M.tapes + 1) × (Fin (M.tapes + 1) → Word))
  | 0, _, _ => none
  | f + 1, pc, t => match M.program pc with
    | .halt k => some (k, t)
    | .push k b q => M.runStore o f q (Function.update t k (b :: t k))
    | .pop k q₀ q₁ q₂ => match t k with
      | [] => M.runStore o f q₀ t
      | b :: bs => M.runStore o f (if b then q₂ else q₁) (Function.update t k bs)
    | .ask k q => (o (t k)).bind fun n => M.runStore o f q (Function.update t k (unary n))

theorem Machine.runStore_map (M : Machine) (o : Word → Option ℕ)
    (f : ℕ) (pc : Fin (M.states + 1)) (t : Fin (M.tapes + 1) → Word) :
    (M.runStore o f pc t).map (fun p => p.2 p.1) = M.run o f pc t := by
  induction f generalizing pc t with
  | zero => rfl
  | succ f ih =>
    rw [Machine.runStore, Machine.run]
    cases hp : M.program pc with
    | halt k => rfl
    | push k b q => exact ih _ _
    | pop k q₀ q₁ q₂ =>
      dsimp only
      cases ht : t k with
      | nil => simpa only [ht] using ih q₀ t
      | cons b bs => simpa only [ht] using ih (if b then q₂ else q₁) (Function.update t k bs)
    | ask k q =>
      dsimp only
      cases ho : o (t k) with
      | none => rfl
      | some n => simpa only [ho, Option.bind_some] using ih q (Function.update t k (unary n))

theorem Machine.runStore_of_run (M : Machine) (o : Word → Option ℕ)
    (f : ℕ) (pc : Fin (M.states + 1)) (t : Fin (M.tapes + 1) → Word)
    (w : Word) (h : M.run o f pc t = some w) :
    ∃ k u, M.runStore o f pc t = some (k,u) ∧ u k = w := by
  rw [← M.runStore_map] at h
  cases hr : M.runStore o f pc t with
  | none => simp [hr] at h
  | some p =>
    refine ⟨p.1,p.2,rfl,?_⟩
    simpa only [hr, Option.map, Option.some.injEq] using h

/-- All final tapes, not only the output, have a bounded length. -/
theorem Machine.runStore_length (M : Machine) (o : Word → Option ℕ) (b : ℕ)
    (hb : ∀ q n, o q = some n → n ≤ b)
    (f : ℕ) (pc : Fin (M.states + 1))
    (t : Fin (M.tapes + 1) → Word) (L : ℕ)
    (ht : ∀ a, (t a).length ≤ L) (k : Fin (M.tapes + 1))
    (u : Fin (M.tapes + 1) → Word) (h : M.runStore o f pc t = some (k,u)) :
    ∀ a, (u a).length ≤ L + f * (b + 1) := by
  induction f generalizing pc t L with
  | zero => simp [Machine.runStore] at h
  | succ f ih =>
    have hL : L ≤ L + (b+1) := by omega
    have bound : L + (b+1) + f * (b+1) = L + (f+1) * (b+1) := by
      simp only [Nat.succ_mul]; omega
    have ht' : ∀ k w, w.length ≤ L+(b+1) →
        ∀ a, (Function.update t k w a).length ≤ L+(b+1) := by
      intro k w hw a
      by_cases ha : a=k
      · subst a; simpa using hw
      · simpa [Function.update_of_ne ha] using (ht a).trans hL
    rw [Machine.runStore] at h
    cases hp : M.program pc with
    | halt j =>
      simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      intro a; exact (ht a).trans (by omega)
    | push j bit q =>
      simp only [hp] at h
      simpa only [bound] using ih q _ (L+(b+1))
        (ht' j _ (by simp only [List.length_cons]; have := ht j; omega)) h
    | pop j q₀ q₁ q₂ =>
      simp only [hp] at h
      cases hj : t j with
      | nil =>
        simp only [hj] at h
        simpa only [bound] using ih q₀ t (L+(b+1)) (fun a => (ht a).trans hL) h
      | cons bit bs =>
        simp only [hj] at h
        have hbs : bs.length ≤ L+(b+1) := by have := ht j; simp only [hj,List.length_cons] at this; omega
        simpa only [bound] using ih _ _ (L+(b+1)) (ht' j bs hbs) h
    | ask j q =>
      simp only [hp] at h
      cases ho : o (t j) with
      | none => simp [ho] at h
      | some n =>
        simp only [ho, Option.bind_some] at h
        have hn := hb _ _ ho
        simpa only [bound] using ih q _ (L+(b+1))
          (ht' j (unary n) (by simp [unary]; omega)) h

end HomHardness
#print axioms HomHardness.Machine.runStore_length
