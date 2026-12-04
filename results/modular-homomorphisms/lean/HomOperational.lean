import HomCoding

/-! Operational facts about the literal finite-control oracle machine.
These lemmas do not compile an arbitrary arithmetic query tree. -/
namespace HomHardness

theorem Machine.run_mono (M : Machine) (o : Word → Option ℕ)
    (f k : ℕ) (pc : Fin (M.states + 1))
    (t : Fin (M.tapes + 1) → Word) (w : Word)
    (h : M.run o f pc t = some w) : M.run o (f + k) pc t = some w := by
  induction f generalizing pc t with
  | zero => simp [Machine.run] at h
  | succ f ih =>
    cases hp : M.program pc with
    | halt a => simpa [Nat.succ_add, Machine.run, hp] using h
    | push a b q =>
      simp only [Machine.run, hp] at h
      simpa only [Nat.succ_add, Machine.run, hp] using ih q _ h
    | pop a q₀ q₁ q₂ =>
      cases ht : t a with
      | nil =>
        simp only [Machine.run, hp, ht] at h
        simpa only [Nat.succ_add, Machine.run, hp, ht] using ih q₀ t h
      | cons b bs =>
        simp only [Machine.run, hp, ht] at h
        simpa only [Nat.succ_add, Machine.run, hp, ht] using ih _ _ h
    | ask a q =>
      cases ho : o (t a) with
      | none => simp [Machine.run, hp, ho] at h
      | some n =>
        simp only [Machine.run, hp, ho, Option.bind_some] at h
        simpa only [Nat.succ_add, Machine.run, hp, ho, Option.bind_some] using ih q _ h

theorem Machine.execute_mono (M : Machine) (o : Word → Option ℕ)
    (f k : ℕ) (input w : Word) (h : M.execute o f input = some w) :
    M.execute o (f + k) input = some w :=
  M.run_mono o f k _ _ w h

/-- No successful query can exceed the input length plus the running time
times one plus the largest oracle answer. This uses literal tape lengths. -/
theorem Machine.run_length (M : Machine) (o : Word → Option ℕ) (b : ℕ)
    (hb : ∀ q n, o q = some n → n ≤ b)
    (f : ℕ) (pc : Fin (M.states + 1))
    (t : Fin (M.tapes + 1) → Word) (L : ℕ)
    (ht : ∀ a, (t a).length ≤ L) (w : Word)
    (h : M.run o f pc t = some w) :
    w.length ≤ L + f * (b + 1) := by
  induction f generalizing pc t L with
  | zero => simp [Machine.run] at h
  | succ f ih =>
    have le_next : L + 1 + f * (b + 1) ≤ L + (f + 1) * (b + 1) := by simp only [Nat.add_mul, one_mul]; omega
    cases hp : M.program pc with
    | halt a =>
      simp only [Machine.run, hp, Option.some.injEq] at h
      subst w
      exact (ht a).trans (by omega)
    | push a bit q =>
      simp only [Machine.run, hp] at h
      apply (ih q _ (L + 1) (by
        intro a'
        by_cases he : a' = a
        · subst a'
          simpa using Nat.succ_le_succ (ht a)
        · simp only [Function.update_of_ne he]
          exact (ht a').trans (Nat.le_succ L)) h).trans le_next
    | pop a q₀ q₁ q₂ =>
      cases hta : t a with
      | nil =>
        simp only [Machine.run, hp, hta] at h
        exact (ih q₀ t L ht h).trans (by omega)
      | cons bit bs =>
        simp only [Machine.run, hp, hta] at h
        apply (ih _ _ L (by
          intro a'
          by_cases he : a' = a
          · subst a'
            have hh : bs.length + 1 ≤ L := by simpa [hta] using ht a
            simpa using (show bs.length ≤ L by omega)
          · simpa only [Function.update_of_ne he] using ht a') h).trans (by omega)
    | ask a q =>
      cases ho : o (t a) with
      | none => simp [Machine.run, hp, ho] at h
      | some n =>
        simp only [Machine.run, hp, ho, Option.bind_some] at h
        have hn := hb _ _ ho
        have ht' : ∀ a', (Function.update t a (unary n) a').length ≤ L + b + 1 := by
          intro a'
          by_cases he : a' = a
          · subst a'
            simp [unary]
            omega
          · simp only [Function.update_of_ne he]
            exact (ht a').trans (by omega)
        exact (ih q _ (L + b + 1) ht' h).trans (by simp only [Nat.add_mul, one_mul]; omega)

def queryIdentity : Machine where
  states := 1
  tapes := 0
  program pc := if pc = 0 then .ask 0 1 else .halt 0

theorem queryIdentity_execute (o : Word → Option ℕ) (w : Word) (n : ℕ)
    (h : o w = some n) :
    queryIdentity.execute o 2 w = some (unary n) := by
  simp [Machine.execute, Machine.run, queryIdentity, Function.update, h]

/-- Every unambiguously encoded problem reduces to itself by one actual query. -/
theorem PolyTuringLe.refl (A : CountingProblem) (hA : Function.Injective A.encode) :
    PolyTuringLe A A := by
  have ho := givesAnswers_of_injective A hA
  refine ⟨ho, queryIdentity, 2, 0, ?_⟩
  intro x
  simp only [pow_zero, mul_one]
  exact queryIdentity_execute _ _ _ ((ho _ _).2 ⟨x, rfl, rfl⟩)

/-- A semantically equal problem with the same binary input words can be used
with the literal identity-query machine. An algorithm for encoding a different
word is a separate operational obligation. -/
theorem polyTuringLe_same_words (A B : CountingProblem)
    (hB : Function.Injective B.encode)
    (f : A.Input → B.Input) (he : ∀ x, B.encode (f x) = A.encode x)
    (hv : ∀ x, B.value (f x) = A.value x) :
    PolyTuringLe A B := by
  have ho := givesAnswers_of_injective B hB
  refine ⟨ho, queryIdentity, 2, 0, ?_⟩
  intro x
  simp only [pow_zero, mul_one]
  exact queryIdentity_execute _ _ _ ((ho _ _).2 ⟨f x, he x, hv x⟩)

end HomHardness

#print axioms HomHardness.Machine.run_mono
#print axioms HomHardness.Machine.execute_mono
#print axioms HomHardness.Machine.run_length
#print axioms HomHardness.queryIdentity_execute
#print axioms HomHardness.PolyTuringLe.refl
#print axioms HomHardness.polyTuringLe_same_words


namespace HomHardness

def Machine.afterQuery (M : Machine) : Machine where
  states := M.states + M.tapes + 1
  tapes := M.tapes
  program pc :=
    if h : pc.val < M.states + 1 then
      let state (s : Fin (M.states + 1)) : Fin (M.states + M.tapes + 1 + 1) :=
        ⟨s.val, by omega⟩
      let finish (k : Fin (M.tapes + 1)) : Fin (M.states + M.tapes + 1 + 1) :=
        ⟨M.states + 1 + k.val, by omega⟩
      match M.program ⟨pc.val, h⟩ with
      | .push k b q => .push k b (state q)
      | .pop k q₀ q₁ q₂ => .pop k (state q₀) (state q₁) (state q₂)
      | .ask k q => .ask k (state q)
      | .halt k => .ask k (finish k)
    else .halt ⟨pc.val - (M.states + 1), by omega⟩

def Machine.queryState (M : Machine) (pc : Fin (M.states + 1)) :
    Fin (M.afterQuery.states + 1) := ⟨pc.val, by simp only [afterQuery]; omega⟩

def Machine.queryFinish (M : Machine) (k : Fin (M.tapes + 1)) :
    Fin (M.afterQuery.states + 1) :=
  ⟨M.states + 1 + k.val, by simp only [afterQuery]; omega⟩

theorem Machine.afterQuery_original (M : Machine) (pc : Fin (M.states + 1)) :
    M.afterQuery.program (M.queryState pc) =
      match M.program pc with
      | .push k b q => .push k b (M.queryState q)
      | .pop k q₀ q₁ q₂ => .pop k (M.queryState q₀) (M.queryState q₁) (M.queryState q₂)
      | .ask k q => .ask k (M.queryState q)
      | .halt k => .ask k (M.queryFinish k) := by
  simp [afterQuery, queryState, queryFinish, pc.isLt]

theorem Machine.afterQuery_finish (M : Machine) (k : Fin (M.tapes + 1)) :
    M.afterQuery.program (M.queryFinish k) = .halt k := by
  simp [afterQuery, queryFinish]

/-- Append one real oracle call to any successful oracle-free preprocessing run.
The appended program has finitely many states and uses the same finite tapes. -/
theorem Machine.afterQuery_run (M : Machine) (o : Word → Option ℕ)
    (f : ℕ) (pc : Fin (M.states + 1))
    (t : Fin (M.tapes + 1) → Word) (w : Word) (n : ℕ)
    (h : M.run (fun _ => none) f pc t = some w) (ho : o w = some n) :
    M.afterQuery.run o (f + 1) (M.queryState pc) t = some (unary n) := by
  induction f generalizing pc t with
  | zero => simp [Machine.run] at h
  | succ f ih =>
    rw [Nat.succ_add, Machine.run, M.afterQuery_original]
    cases hp : M.program pc with
    | push k bit q =>
      simp only [Machine.run, hp] at h
      simpa only using ih q _ h
    | pop k q₀ q₁ q₂ =>
      cases ht : t k with
      | nil =>
        simp only [Machine.run, hp, ht] at h
        simpa only [ht] using ih q₀ t h
      | cons bit bs =>
        simp only [Machine.run, hp, ht] at h
        cases bit <;> simp_all
    | ask k q => simp [Machine.run, hp] at h
    | halt k =>
      simp only [Machine.run, hp, Option.some.injEq] at h
      subst w
      simp only [ho, Option.bind_some]
      simp [Machine.run, M.afterQuery_finish]

/-- A concrete, unary-output oracle-free word transducer with a polynomial
bound in the actual length of its input word. -/
def PolyWordMap (encodeA : α → Word) (encodeB : β → Word) (f : α → β) : Prop :=
  ∃ (M : Machine) (c d : ℕ), ∀ x,
    M.execute (fun _ => none) (c * (1 + (encodeA x).length) ^ d)
      (encodeA x) = some (encodeB (f x))

theorem polyTuringLe_of_polyWordMap (A B : CountingProblem)
    (hB : Function.Injective B.encode) (f : A.Input → B.Input)
    (hv : ∀ x, B.value (f x) = A.value x)
    (hm : PolyWordMap A.encode B.encode f) :
    PolyTuringLe A B := by
  obtain ⟨M, c, d, hm⟩ := hm
  have ho := givesAnswers_of_injective B hB
  refine ⟨ho, M.afterQuery, c + 1, d, ?_⟩
  intro x
  have hx : standardOracle B (B.encode (f x)) = some (A.value x) :=
    (ho _ _).2 ⟨f x, rfl, hv x⟩
  have h := M.afterQuery_run (standardOracle B) _ 0 _ _ _ (hm x) hx
  have hzero : M.queryState 0 = 0 := Fin.ext rfl
  change M.afterQuery.execute _ (c * (1 + (A.encode x).length) ^ d + 1) _
    = some (unary (A.value x)) at h
  have hn : 1 ≤ (1 + (A.encode x).length) ^ d := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero d (by omega))
  have hbound : c * (1 + (A.encode x).length) ^ d + 1 ≤
      (c + 1) * (1 + (A.encode x).length) ^ d := by
    simp only [Nat.add_mul, one_mul]
    omega
  have hz := M.afterQuery.execute_mono (standardOracle B)
    (c * (1 + (A.encode x).length) ^ d + 1)
    ((c + 1) * (1 + (A.encode x).length) ^ d -
      (c * (1 + (A.encode x).length) ^ d + 1)) _ _ h
  simpa only [Nat.add_sub_of_le hbound] using hz

end HomHardness

#print axioms HomHardness.Machine.afterQuery_run
#print axioms HomHardness.polyTuringLe_of_polyWordMap
