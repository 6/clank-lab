import HomOperational

namespace HomHardness

/-- A finite-control, one-stack word preprocessor. Every transition is one
literal stack push or pop. No oracle or arbitrary word function is a step. -/
inductive WordStep (State : Type) where
  | push (bit : Bool) (next : State)
  | pop (empty zero one : State)
  | halt

structure WordProgram where
  states : ℕ
  program : Fin (states + 1) → WordStep (Fin (states + 1))

def WordProgram.run (N : WordProgram) : ℕ → Fin (N.states + 1) → Word → Option Word
  | 0, _, _ => none
  | f + 1, pc, w => match N.program pc with
    | .halt => some w
    | .push b q => N.run f q (b :: w)
    | .pop q₀ q₁ q₂ => match w with
      | [] => N.run f q₀ []
      | b :: bs => N.run f (if b then q₂ else q₁) bs

def WordProgram.execute (N : WordProgram) (f : ℕ) (w : Word) := N.run f 0 w

def inlineWidth (N : WordProgram) := N.states + 3

def inlineOuter (M : Machine) (N : WordProgram) (q : Fin (M.states + 1)) :
    Fin (M.states * inlineWidth N + N.states + 2 + 1) :=
  ⟨q.val * inlineWidth N, by
    have h := q.isLt
    have hn : 0 < inlineWidth N := by simp [inlineWidth]
    have := Nat.mul_lt_mul_of_pos_right h hn
    simp only [Nat.add_mul, one_mul, inlineWidth] at *
    omega⟩

def inlineInner (M : Machine) (N : WordProgram) (q : Fin (M.states + 1))
    (r : Fin (N.states + 1)) : Fin (M.states * inlineWidth N + N.states + 2 + 1) :=
  ⟨q.val * inlineWidth N + 2 + r.val, by
    have hq := q.isLt
    have hr := r.isLt
    have hn : 0 < inlineWidth N := by simp [inlineWidth]
    have := Nat.mul_le_mul_right (inlineWidth N) (Nat.le_of_lt_succ hq)
    simp only [Nat.add_mul, one_mul, inlineWidth] at *
    omega⟩

def inlineEntry (M : Machine) (N : WordProgram) (q : Fin (M.states + 1)) :
    Fin (M.states * inlineWidth N + N.states + 2 + 1) :=
  ⟨q.val * inlineWidth N + 1, by
    have hq := q.isLt
    have hn : 0 < inlineWidth N := by simp [inlineWidth]
    have := Nat.mul_le_mul_right (inlineWidth N) (Nat.le_of_lt_succ hq)
    simp only [Nat.add_mul, one_mul, inlineWidth] at *
    omega⟩

def inlinePC (M : Machine) (N : WordProgram)
    (s : Fin (M.states * inlineWidth N + N.states + 2 + 1)) : Fin (M.states + 1) :=
  ⟨s.val / inlineWidth N, by
    apply Nat.div_lt_of_lt_mul
    have h := s.isLt
    convert h using 1
    simp only [inlineWidth, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_one, one_mul]
    omega⟩

def Machine.inlineWord (M : Machine) (N : WordProgram) : Machine where
  states := M.states * inlineWidth N + N.states + 2
  tapes := M.tapes
  program s :=
    let pc := inlinePC M N s
    if s.val % inlineWidth N = 0 then
      match M.program pc with
      | .push k b q => .push k b (inlineOuter M N q)
      | .pop k q₀ q₁ q₂ => .pop k (inlineOuter M N q₀) (inlineOuter M N q₁) (inlineOuter M N q₂)
      | .ask k _ => .push k false (inlineEntry M N pc)
      | .halt k => .halt k
    else if h : s.val % inlineWidth N = 1 then
      match M.program pc with
      | .ask k _ => .pop k (inlineInner M N pc 0) (inlineInner M N pc 0) (inlineInner M N pc 0)
      | _ => .halt 0
    else
      let npc : Fin (N.states + 1) := ⟨s.val % inlineWidth N - 2, by
        have hm := Nat.mod_lt s.val (show 0 < inlineWidth N by simp [inlineWidth])
        simp only [inlineWidth] at *
        omega⟩
      match M.program pc with
      | .ask k q => match N.program npc with
        | .push b r => .push k b (inlineInner M N pc r)
        | .pop r₀ r₁ r₂ => .pop k (inlineInner M N pc r₀) (inlineInner M N pc r₁) (inlineInner M N pc r₂)
        | .halt => .ask k (inlineOuter M N q)
      | _ => .halt 0

@[simp] theorem inlinePC_outer (M : Machine) (N : WordProgram) (q : Fin (M.states + 1)) :
    inlinePC M N (inlineOuter M N q) = q := by
  apply Fin.ext
  simp [inlinePC, inlineOuter, inlineWidth]

@[simp] theorem inlinePC_entry (M : Machine) (N : WordProgram) (q : Fin (M.states + 1)) :
    inlinePC M N (inlineEntry M N q) = q := by
  apply Fin.ext
  simp [inlinePC, inlineEntry, Nat.add_div, inlineWidth]

@[simp] theorem inlinePC_inner (M : Machine) (N : WordProgram) (q : Fin (M.states + 1))
    (r : Fin (N.states + 1)) : inlinePC M N (inlineInner M N q r) = q := by
  apply Fin.ext
  have hr : 2 + r.val < inlineWidth N := by have := r.isLt; simp only [inlineWidth]; omega
  simp only [inlinePC, inlineInner, Fin.val_mk]
  rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by simp [inlineWidth]),
    Nat.div_eq_of_lt hr, Nat.zero_add]

theorem Machine.inlineWord_outer (M : Machine) (N : WordProgram) (q : Fin (M.states + 1)) :
    (M.inlineWord N).program (inlineOuter M N q) =
      match M.program q with
      | .push k b r => .push k b (inlineOuter M N r)
      | .pop k r₀ r₁ r₂ => .pop k (inlineOuter M N r₀) (inlineOuter M N r₁) (inlineOuter M N r₂)
      | .ask k _ => .push k false (inlineEntry M N q)
      | .halt k => .halt k := by
  simp only [Machine.inlineWord, inlinePC_outer]
  simp only [inlineOuter, Fin.val_mk, Nat.mul_mod_left, if_pos rfl]
  simp

theorem Machine.inlineWord_entry (M : Machine) (N : WordProgram) (q r : Fin (M.states + 1))
    (k : Fin (M.tapes + 1)) (hq : M.program q = .ask k r) :
    (M.inlineWord N).program (inlineEntry M N q) =
      .pop k (inlineInner M N q 0) (inlineInner M N q 0) (inlineInner M N q 0) := by
  simp only [Machine.inlineWord, inlinePC_entry]
  have hm : (inlineEntry M N q).val % inlineWidth N = 1 := by
    simp [inlineEntry, inlineWidth]
  simp only [hm, Nat.one_ne_zero, if_false, hq]
  simp

theorem Machine.inlineWord_inner (M : Machine) (N : WordProgram) (q r : Fin (M.states + 1))
    (k : Fin (M.tapes + 1)) (hq : M.program q = .ask k r) (npc : Fin (N.states + 1)) :
    (M.inlineWord N).program (inlineInner M N q npc) =
      match N.program npc with
      | .push b s => .push k b (inlineInner M N q s)
      | .pop s₀ s₁ s₂ => .pop k (inlineInner M N q s₀) (inlineInner M N q s₁) (inlineInner M N q s₂)
      | .halt => .ask k (inlineOuter M N r) := by
  have hr : 2 + npc.val < inlineWidth N := by have := npc.isLt; simp only [inlineWidth]; omega
  have h0 : 2 + npc.val ≠ 0 := by omega
  have h1 : 2 + npc.val ≠ 1 := by omega
  have hm : (inlineInner M N q npc).val % inlineWidth N = 2 + npc.val := by
    simp only [inlineInner, Fin.val_mk, Nat.add_assoc, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hr]
  simp only [Machine.inlineWord, inlinePC_inner, hm, if_neg h0, dif_neg h1, hq]
  have he : (⟨2 + npc.val - 2, by omega⟩ : Fin (N.states + 1)) = npc := by
    apply Fin.ext; simp
  simp only [he]

/-- Literal inlining of a word preprocessor at one adaptive query.
Only the selected query stack is touched; the other original stacks retain
all their data. The overhead is the actual preprocessor step count. -/
theorem Machine.inlineWord_inner_run (M : Machine) (N : WordProgram)
    (pc next : Fin (M.states + 1)) (k : Fin (M.tapes + 1))
    (hp : M.program pc = .ask k next) (o : Word → Option ℕ)
    (g f : ℕ) (npc : Fin (N.states + 1)) (t : Fin (M.tapes + 1) → Word)
    (query : Word) (v : ℕ) (output : Word)
    (hN : N.run g npc (t k) = some query) (ho : o query = some v)
    (hcont : (M.inlineWord N).run o f (inlineOuter M N next)
      (Function.update t k (unary v)) = some output) :
    (M.inlineWord N).run o (g + f) (inlineInner M N pc npc) t = some output := by
  induction g generalizing npc t with
  | zero => simp [WordProgram.run] at hN
  | succ g ih =>
    rw [Nat.succ_add, Machine.run, M.inlineWord_inner N pc next k hp]
    cases hn : N.program npc with
    | halt =>
      simp only [WordProgram.run, hn, Option.some.injEq] at hN
      subst query
      simp only [ho, Option.bind_some]
      have hx := (M.inlineWord N).run_mono o f g _ _ _ hcont
      simpa [Nat.add_comm] using hx
    | push bit q =>
      simp only [WordProgram.run, hn] at hN
      apply ih q (Function.update t k (bit :: t k))
      · simpa using hN
      · simpa using hcont
    | pop q₀ q₁ q₂ =>
      cases ht : t k with
      | nil =>
        simp only [WordProgram.run, hn, ht] at hN
        simpa only [ht] using ih q₀ t (by simpa only [ht] using hN) hcont
      | cons bit bs =>
        simp only [WordProgram.run, hn, ht] at hN
        cases bit <;> simp only [Bool.false_eq_true, if_false, if_true] at *
        · simpa only [ht] using ih q₁ (Function.update t k bs)
            (by simpa using hN) (by simpa using hcont)
        · simpa only [ht] using ih q₂ (Function.update t k bs)
            (by simpa using hN) (by simpa using hcont)

/-- A complete substituted oracle call costs two literal control steps plus
one execution of the preprocessor; its halt is the actual oracle call. -/
theorem Machine.inlineWord_ask_run (M : Machine) (N : WordProgram)
    (pc next : Fin (M.states + 1)) (k : Fin (M.tapes + 1))
    (hp : M.program pc = .ask k next) (o : Word → Option ℕ)
    (g f : ℕ) (t : Fin (M.tapes + 1) → Word)
    (query : Word) (v : ℕ) (output : Word)
    (hN : N.execute g (t k) = some query) (ho : o query = some v)
    (hcont : (M.inlineWord N).run o f (inlineOuter M N next)
      (Function.update t k (unary v)) = some output) :
    (M.inlineWord N).run o (g + f + 2) (inlineOuter M N pc) t = some output := by
  have hf : g + f + 2 = (g + f + 1) + 1 := by omega
  rw [hf, Machine.run, M.inlineWord_outer, hp]
  dsimp only
  rw [Machine.run, M.inlineWord_entry N pc next k hp]
  simpa using M.inlineWord_inner_run N pc next k hp o g f 0 t query v output hN ho hcont

theorem tape_update_length {ι : Type} [DecidableEq ι] (t : ι → Word)
    (L L' : ℕ) (ht : ∀ i, (t i).length ≤ L) (hL : L ≤ L') (k : ι) (w : Word)
    (hw : w.length ≤ L') : ∀ i, ((Function.update t k w) i).length ≤ L' := by
  intro i
  by_cases hi : i = k
  · subst i; simpa using hw
  · simpa [Function.update_of_ne hi] using (ht i).trans hL

/-- Adaptive substitution in the literal finite machine model. The query
preprocessor runs on the actual query tape. The contract is required only up
to the proved maximum reachable query length, not on unbounded inputs. -/
theorem Machine.inlineWord_run (M : Machine) (N : WordProgram)
    (o o' : Word → Option ℕ) (b cap g : ℕ)
    (hb : ∀ q n, o q = some n → n ≤ b)
    (hmap : ∀ q n, q.length ≤ cap → o q = some n →
      ∃ q', N.execute g q = some q' ∧ o' q' = some n)
    (f : ℕ) (pc : Fin (M.states + 1)) (t : Fin (M.tapes + 1) → Word)
    (L : ℕ) (ht : ∀ k, (t k).length ≤ L)
    (hcap : L + f * (b + 1) ≤ cap) (out : Word)
    (h : M.run o f pc t = some out) :
    (M.inlineWord N).run o' (f * (g + 2)) (inlineOuter M N pc) t = some out := by
  induction f generalizing pc t L with
  | zero => simp [Machine.run] at h
  | succ f ih =>
    have hcap' : (L + (b + 1)) + f * (b + 1) ≤ cap := by
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcap
    have hL : L ≤ L + (b + 1) := by omega
    have hmain : ∀ pc' t', (∀ k, (t' k).length ≤ L + (b + 1)) →
        M.run o f pc' t' = some out →
        (M.inlineWord N).run o' (f * (g + 2)) (inlineOuter M N pc') t' = some out :=
      fun pc' t' ht' h' => ih pc' t' (L + (b + 1)) ht' hcap' h'
    cases hp : M.program pc with
    | halt k =>
      simp only [Machine.run, hp, Option.some.injEq] at h
      subst out
      have hs : (M.inlineWord N).run o' 1 (inlineOuter M N pc) t = some (t k) := by
        simp [Machine.run, M.inlineWord_outer, hp]
      have hz := (M.inlineWord N).run_mono o' 1
        ((f + 1) * (g + 2) - 1) _ _ _ hs
      have hpos : 1 ≤ (f + 1) * (g + 2) := by
        have := Nat.mul_pos (by omega : 0 < f + 1) (by omega : 0 < g + 2)
        omega
      simpa only [Nat.add_sub_of_le hpos] using hz
    | push k bit q =>
      simp only [Machine.run, hp] at h
      have ht' := tape_update_length t L (L + (b + 1)) ht hL k (bit :: t k)
        (by simp only [List.length_cons]; have := ht k; omega)
      have hs : (M.inlineWord N).run o' (f * (g + 2) + 1)
          (inlineOuter M N pc) t = some out := by
        rw [Machine.run, M.inlineWord_outer, hp]
        exact hmain q _ ht' h
      have hz := (M.inlineWord N).run_mono o' (f * (g + 2) + 1) (g + 1) _ _ _ hs
      have he : f * (g + 2) + 1 + (g + 1) = (f + 1) * (g + 2) := by
        rw [Nat.succ_mul]
        omega
      simpa only [he] using hz
    | pop k q₀ q₁ q₂ =>
      have hs : (M.inlineWord N).run o' (f * (g + 2) + 1)
          (inlineOuter M N pc) t = some out := by
        rw [Machine.run, M.inlineWord_outer, hp]
        cases htape : t k with
        | nil =>
          simp only [Machine.run, hp, htape] at h
          simpa only [htape] using hmain q₀ t (fun k => (ht k).trans hL) h
        | cons bit bs =>
          have hbs : bs.length ≤ L + (b + 1) := by
            have hx := ht k
            simp only [htape, List.length_cons] at hx
            omega
          have ht' := tape_update_length t L (L + (b + 1)) ht hL k bs hbs
          simp only [Machine.run, hp, htape] at h
          cases bit <;> simp_all
      have hz := (M.inlineWord N).run_mono o' (f * (g + 2) + 1) (g + 1) _ _ _ hs
      have he : f * (g + 2) + 1 + (g + 1) = (f + 1) * (g + 2) := by
        rw [Nat.succ_mul]
        omega
      simpa only [he] using hz
    | ask k q =>
      cases ho : o (t k) with
      | none => simp [Machine.run, hp, ho] at h
      | some n =>
        simp only [Machine.run, hp, ho, Option.bind_some] at h
        have hlen : (t k).length ≤ cap := (ht k).trans (by omega)
        obtain ⟨query, hN, ho'⟩ := hmap (t k) n hlen ho
        have hn := hb (t k) n ho
        have ht' := tape_update_length t L (L + (b + 1)) ht hL k (unary n)
          (by simp [unary]; omega)
        have hc := hmain q _ ht' h
        have hs := M.inlineWord_ask_run N pc q k hp o' g (f * (g + 2)) t
          query n out hN ho' hc
        simpa only [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hs

theorem WordProgram.run_mono (N : WordProgram) (f k : ℕ) (pc : Fin (N.states + 1))
    (w v : Word) (h : N.run f pc w = some v) : N.run (f + k) pc w = some v := by
  induction f generalizing pc w with
  | zero => simp [WordProgram.run] at h
  | succ f ih =>
    rw [Nat.succ_add, WordProgram.run]
    cases hp : N.program pc with
    | halt => simpa [WordProgram.run, hp] using h
    | push b q =>
      simp only [WordProgram.run, hp] at h
      exact ih q _ h
    | pop q₀ q₁ q₂ =>
      cases hw : w with
      | nil =>
        simp only [WordProgram.run, hp, hw] at h
        exact ih q₀ [] h
      | cons b bs =>
        simp only [WordProgram.run, hp, hw] at h
        exact ih _ bs h

theorem WordProgram.execute_mono (N : WordProgram) (f g : ℕ) (w v : Word)
    (hfg : f ≤ g) (h : N.execute f w = some v) : N.execute g w = some v := by
  have := N.run_mono f (g - f) 0 w v h
  simpa only [Nat.add_sub_of_le hfg] using this

/-- Explicit polynomial bound for adaptive preprocessing. -/
theorem inline_cost_bound (a r b c d L : ℕ) :
    (a * (1 + L) ^ r) * (c * (1 + (L + a * (1 + L) ^ r * (b + 1))) ^ d + 2) ≤
      (a * (c * (a * (b + 1) + 2) ^ d + 2)) * (1 + L) ^ (r + (r + 1) * d) := by
  let P := 1 + L
  let R := P ^ (r + 1)
  let C := a * (b + 1) + 2
  have hP : 1 ≤ P := by dsimp [P]; omega
  have hR : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hPr : P ^ r ≤ R := by
    dsimp [R]
    rw [pow_succ]
    simpa using Nat.mul_le_mul_left (P ^ r) hP
  have hL : L ≤ R := by
    have hx : P ≤ R := by
      dsimp [R]
      rw [pow_succ]
      have hn : 1 ≤ P ^ r := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
      simpa using Nat.mul_le_mul_right P hn
    dsimp [P] at hx
    omega
  have hF : a * P ^ r * (b + 1) ≤ (a * (b + 1)) * R := by
    have hx := Nat.mul_le_mul_right (b + 1) (Nat.mul_le_mul_left a hPr)
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hx
  have hcap : 1 + (L + a * P ^ r * (b + 1)) ≤ C * R := by
    dsimp [C]
    rw [Nat.add_mul]
    omega
  have hpow := Nat.pow_le_pow_left hcap d
  have hg : c * (1 + (L + a * P ^ r * (b + 1))) ^ d ≤
      (c * C ^ d) * R ^ d := by
    simpa only [Nat.mul_pow, Nat.mul_assoc] using Nat.mul_le_mul_left c hpow
  have hRd : 1 ≤ R ^ d := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have htwo : 2 ≤ 2 * R ^ d := by simpa using Nat.mul_le_mul_left 2 hRd
  have hgg : c * (1 + (L + a * P ^ r * (b + 1))) ^ d + 2 ≤
      (c * C ^ d + 2) * R ^ d := by
    rw [Nat.add_mul]
    omega
  have hh := Nat.mul_le_mul_left (a * P ^ r) hgg
  have hp : P ^ r * R ^ d = P ^ (r + (r + 1) * d) := by
    dsimp [R]
    rw [← pow_mul, ← pow_add]
  have he : (a * P ^ r) * ((c * C ^ d + 2) * R ^ d) =
      (a * (c * C ^ d + 2)) * P ^ (r + (r + 1) * d) := by
    rw [← hp]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact hh.trans_eq he

/-- Honest polynomial-time oracle composition for a concrete finite-control
one-stack encoded gadget. The encoding and value obligations explicitly
range over legal source instances. -/
theorem polyTuringLe_inline_word (A B C : CountingProblem) (hAB : PolyTuringLe A B)
    (hC : Function.Injective C.encode) (b : ℕ) (hb : ∀ y, B.value y ≤ b)
    (f : B.Input → C.Input) (hv : ∀ y, C.value (f y) = B.value y)
    (N : WordProgram) (c d : ℕ)
    (hN : ∀ y, N.execute (c * (1 + (B.encode y).length) ^ d) (B.encode y) =
      some (C.encode (f y))) : PolyTuringLe A C := by
  obtain ⟨hB, M, a, r, hM⟩ := hAB
  have hc := givesAnswers_of_injective C hC
  refine ⟨hc, M.inlineWord N, a * (c * (a * (b + 1) + 2) ^ d + 2),
    r + (r + 1) * d, ?_⟩
  intro x
  let L := (A.encode x).length
  let fuel := a * (1 + L) ^ r
  let cap := L + fuel * (b + 1)
  let g := c * (1 + cap) ^ d
  have hbo : ∀ q n, standardOracle B q = some n → n ≤ b := by
    intro q n hn
    obtain ⟨y, _, hy⟩ := (hB q n).mp hn
    simpa only [hy] using hb y
  have hmap : ∀ q n, q.length ≤ cap → standardOracle B q = some n →
      ∃ q', N.execute g q = some q' ∧ standardOracle C q' = some n := by
    intro q n hlen hn
    obtain ⟨y, he, hy⟩ := (hB q n).mp hn
    refine ⟨C.encode (f y), ?_, (hc _ _).mpr ⟨f y, rfl, (hv y).trans hy⟩⟩
    have hsmall : c * (1 + (B.encode y).length) ^ d ≤ g := by
      dsimp [g]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      simpa only [he] using Nat.add_le_add_left hlen 1
    simpa only [he] using N.execute_mono _ g _ _ hsmall (hN y)
  have ht : ∀ (k : Fin (M.tapes + 1)), ((Function.update (fun _ => []) 0 (A.encode x)) k).length ≤ L := by
    intro k
    by_cases hk : k = 0
    · subst k; simp [L]
    · simp [Function.update_of_ne hk]
  have hs := M.inlineWord_run N (standardOracle B) (standardOracle C) b cap g
    hbo hmap fuel 0 _ L ht (Nat.le_refl _) (unary (A.value x)) (hM x)
  have hz : inlineOuter M N 0 = 0 := by apply Fin.ext; simp [inlineOuter]
  have hsf : (M.inlineWord N).execute (standardOracle C) (fuel * (g + 2)) (A.encode x) =
      some (unary (A.value x)) := by
    simpa only [Machine.execute, hz] using hs
  have hbound := inline_cost_bound a r b c d L
  have hh := (M.inlineWord N).execute_mono (standardOracle C) (fuel * (g + 2))
    ((a * (c * (a * (b + 1) + 2) ^ d + 2)) * (1 + L) ^ (r + (r + 1) * d)
      - fuel * (g + 2)) (A.encode x) _ hsf
  have hbound' : fuel * (g + 2) ≤
      (a * (c * (a * (b + 1) + 2) ^ d + 2)) * (1 + L) ^ (r + (r + 1) * d) := hbound
  simpa only [Nat.add_sub_of_le hbound'] using hh

end HomHardness

#print axioms HomHardness.Machine.inlineWord_run
#print axioms HomHardness.inline_cost_bound
#print axioms HomHardness.polyTuringLe_inline_word
