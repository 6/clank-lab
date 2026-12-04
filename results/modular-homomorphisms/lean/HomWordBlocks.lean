import HomOracleCompose

/-! A structured program for binary word stacks. Every primitive below has one
instruction in the literal machine. Sequential composition has no dispatch cost.
A loop tests its selected stack with an actual pop at each iteration. -/
namespace HomHardness
namespace Blocks

inductive Block (T : Type)
  | skip
  | push (dst : T) (bit : Bool)
  | query (tape : T)
  | seq (first second : Block T)
  | branch (src : T) (empty zero one : Block T)
  | loop (src : T) (zero one : Block T)

namespace Block
variable {T : Type}

def Pos : Block T → Type
  | .skip | .push .. | .query .. => Unit
  | .seq a b => a.Pos ⊕ b.Pos
  | .branch _ a b c => Unit ⊕ (a.Pos ⊕ (b.Pos ⊕ c.Pos))
  | .loop _ a b => Unit ⊕ (a.Pos ⊕ b.Pos)

noncomputable instance posFintype : (c : Block T) → Fintype c.Pos
  | .skip | .push .. | .query .. => inferInstanceAs (Fintype Unit)
  | .seq a b =>
    letI := posFintype a
    letI := posFintype b
    inferInstanceAs (Fintype (_ ⊕ _))
  | .branch _ a b c =>
    letI := posFintype a
    letI := posFintype b
    letI := posFintype c
    inferInstanceAs (Fintype (Unit ⊕ (_ ⊕ (_ ⊕ _))))
  | .loop _ a b =>
    letI := posFintype a
    letI := posFintype b
    inferInstanceAs (Fintype (Unit ⊕ (_ ⊕ _)))

def start : (c : Block T) → c.Pos
  | .skip | .push .. | .query .. => ()
  | .seq a _ => .inl a.start
  | .branch .. | .loop .. => .inl ()

def route {A B : Type} (f : A → B) (exit : Option B) : Option A → Option B
  | none => exit
  | some x => some (f x)

def code : (c : Block T) → c.Pos → Instruction (Option c.Pos) (Option T)
  | .skip, _ => .pop none none none none
  | .push t b, _ => .push (some t) b none
  | .query t, _ => .ask (some t) none
  | .seq a b, .inl x => (a.code x).map (route Sum.inl (some (.inr b.start))) id
  | .seq _ b, .inr x => (b.code x).map (route Sum.inr none) id
  | .branch t a b c, .inl _ => .pop (some t)
      (some (.inr (.inl a.start))) (some (.inr (.inr (.inl b.start))))
      (some (.inr (.inr (.inr c.start))))
  | .branch _ a _ _, .inr (.inl x) => (a.code x).map (route (Sum.inr ∘ Sum.inl) none) id
  | .branch _ _ b _, .inr (.inr (.inl x)) =>
      (b.code x).map (route (Sum.inr ∘ Sum.inr ∘ Sum.inl) none) id
  | .branch _ _ _ c, .inr (.inr (.inr x)) =>
      (c.code x).map (route (Sum.inr ∘ Sum.inr ∘ Sum.inr) none) id
  | .loop t a b, .inl _ => .pop (some t) none
      (some (.inr (.inl a.start))) (some (.inr (.inr b.start)))
  | .loop _ a _, .inr (.inl x) =>
      (a.code x).map (route (Sum.inr ∘ Sum.inl) (some (.inl ()))) id
  | .loop _ _ b, .inr (.inr x) =>
      (b.code x).map (route (Sum.inr ∘ Sum.inr) (some (.inl ()))) id

end Block

abbrev Store (T : Type) := T → Word

/-- The no-op uses a permanently empty stack; the ordinary source semantics
ranges over just the user stacks. -/
def pack {T : Type} (s : Store T) : Store (Option T)
  | none => []
  | some t => s t

variable {T : Type} [DecidableEq T]

theorem update_pack (s : Store T) (t : T) (w : Word) :
    Function.update (pack s) (some t) w = pack (Function.update s t w) := by
  funext j
  cases j with
  | none => simp [pack,Function.update_of_ne]
  | some j =>
    by_cases h : j=t
    · subst j; simp [pack]
    · simp [pack,h]

/-- A derivation counts every test, write and oracle call. There is no rule for
an invalid oracle query or a nonterminating loop. -/
inductive Executes (o : Word → Option ℕ) : Block T → Store T → ℕ → Store T → Prop
  | skip (s) : Executes o .skip s 1 s
  | push (t b s) : Executes o (.push t b) s 1 (Function.update s t (b :: s t))
  | query (t s n) (h : o (s t) = some n) :
      Executes o (.query t) s 1 (Function.update s t (unary n))
  | seq {a b s u v f g} (ha : Executes o a s f u) (hb : Executes o b u g v) :
      Executes o (.seq a b) s (f+g) v
  | empty {t a b c s v f} (ht : s t = []) (h : Executes o a s f v) :
      Executes o (.branch t a b c) s (1+f) v
  | zero {t a b c s v w f} (ht : s t = false :: w)
      (h : Executes o b (Function.update s t w) f v) :
      Executes o (.branch t a b c) s (1+f) v
  | one {t a b c s v w f} (ht : s t = true :: w)
      (h : Executes o c (Function.update s t w) f v) :
      Executes o (.branch t a b c) s (1+f) v
  | done {t a b s} (ht : s t = []) : Executes o (.loop t a b) s 1 s
  | loopZero {t a b s u v w f g} (ht : s t = false :: w)
      (h : Executes o a (Function.update s t w) f u) (rec : Executes o (.loop t a b) u g v) :
      Executes o (.loop t a b) s (1+(f+g)) v
  | loopOne {t a b s u v w f g} (ht : s t = true :: w)
      (h : Executes o b (Function.update s t w) f u) (rec : Executes o (.loop t a b) u g v) :
      Executes o (.loop t a b) s (1+(f+g)) v


def bindLabel {A S : Type} (e : A → S) (x : S) : Option A → S
  | none => x
  | some a => e a

theorem map_twice {A B C U : Type} (i : Instruction A U) (f : A → B) (g : B → C) :
    (i.map f id).map g id = i.map (g ∘ f) id := by
  cases i <;> rfl

def Interprets {S : Type} (P : Program S (Option T)) (c : Block T)
    (e : c.Pos → S) (x : S) : Prop :=
  ∀ i, P (e i) = (c.code i).map (bindLabel e x) id

omit [DecidableEq T] in
theorem interprets_sub {S : Type} {P : Program S (Option T)} {c d : Block T}
    {e : c.Pos → S} {x : S} (h : Interprets P c e x) (f : d.Pos → c.Pos)
    (r : Option c.Pos)
    (hc : ∀ i, c.code (f i) = (d.code i).map (Block.route f r) id) :
    Interprets P d (e ∘ f) (bindLabel e x r) := by
  intro i
  rw [Function.comp_apply, h, hc, map_twice]
  congr 1
  funext z
  cases z <;> rfl

/-- Running a compiled block consumes exactly the fuel of the derivation.
The continuation and the surrounding finite program are arbitrary. -/
theorem Executes.sound {S : Type} (P : Program S (Option T)) {o c s n u}
    (h : Executes o c s n u) :
    ∀ (e : c.Pos → S) (x : S), Interprets P c e x → ∀ k,
      P.run o (n+k) (e c.start) (pack s) = P.run o k x (pack u) := by
  induction h with
  | skip s =>
    intro e x hp k
    rw [Nat.one_add, Program.run, hp]
    rfl
  | push t b s =>
    intro e x hp k
    rw [Nat.one_add, Program.run, hp]
    simp only [Block.start, Block.code, Instruction.map, id_eq, bindLabel, update_pack, pack]
  | query t s n ho =>
    intro e x hp k
    rw [Nat.one_add, Program.run, hp]
    simp only [Block.start, Block.code, Instruction.map, id_eq, bindLabel, pack, ho,
      Option.bind_some, update_pack]
    rfl
  | @seq a b s u v f g _ _ ih₁ ih₂ =>
    intro e x hp k
    rw [Nat.add_assoc]
    exact (ih₁ _ _ (interprets_sub hp Sum.inl (some (.inr b.start)) (fun _ => rfl))
      (g+k)).trans (ih₂ _ _ (interprets_sub hp Sum.inr none (fun _ => rfl)) k)
  | @empty t a b c s v f ht _ ih =>
    intro e x hp k
    rw [Nat.add_assoc, Nat.one_add, Program.run, hp]
    simpa only [Block.start, Block.code, Instruction.map, id_eq, bindLabel, pack, ht] using
      ih _ _ (interprets_sub hp (Sum.inr ∘ Sum.inl) none (fun _ => rfl)) k
  | @zero t a b c s v w f ht _ ih =>
    intro e x hp k
    rw [Nat.add_assoc, Nat.one_add, Program.run, hp]
    simpa only [Block.start, Block.code, Instruction.map, id_eq, bindLabel, pack, ht,
      Bool.false_eq_true, ↓reduceIte, update_pack] using
      ih _ _ (interprets_sub hp (Sum.inr ∘ Sum.inr ∘ Sum.inl) none (fun _ => rfl)) k
  | @one t a b c s v w f ht _ ih =>
    intro e x hp k
    rw [Nat.add_assoc, Nat.one_add, Program.run, hp]
    simpa only [Block.start, Block.code, Instruction.map, id_eq, bindLabel, pack, ht,
      ↓reduceIte, update_pack] using
      ih _ _ (interprets_sub hp (Sum.inr ∘ Sum.inr ∘ Sum.inr) none (fun _ => rfl)) k
  | @done t a b s ht =>
    intro e x hp k
    rw [Nat.one_add, Program.run, hp]
    simp only [Block.start, Block.code, Instruction.map, id_eq, bindLabel, pack, ht]
  | @loopZero t a b s u v w f g ht _ _ ih₁ ih₂ =>
    intro e x hp k
    rw [Nat.add_assoc, Nat.one_add, Program.run, hp]
    have hbody := ih₁ _ _ (interprets_sub hp (Sum.inr ∘ Sum.inl) (some (.inl ()))
      (fun _ => rfl)) (g+k)
    simpa only [Block.start, Block.code, Instruction.map, id_eq, bindLabel, pack, ht,
      Bool.false_eq_true, ↓reduceIte, update_pack, Nat.add_assoc] using
      hbody.trans (ih₂ e x hp k)
  | @loopOne t a b s u v w f g ht _ _ ih₁ ih₂ =>
    intro e x hp k
    rw [Nat.add_assoc, Nat.one_add, Program.run, hp]
    have hbody := ih₁ _ _ (interprets_sub hp (Sum.inr ∘ Sum.inr) (some (.inl ()))
      (fun _ => rfl)) (g+k)
    simpa only [Block.start, Block.code, Instruction.map, id_eq, bindLabel, pack, ht,
      ↓reduceIte, update_pack, Nat.add_assoc] using hbody.trans (ih₂ e x hp k)

def finalProgram (c : Block T) (out : T) : Program (Option c.Pos) (Option T)
  | none => .halt (some out)
  | some i => c.code i

omit [DecidableEq T] in
theorem interprets_final (c : Block T) (out : T) :
    Interprets (finalProgram c out) c some none := by
  intro i
  change c.code i = (c.code i).map (bindLabel some none) id
  have hh : bindLabel (some : c.Pos → Option c.Pos) none = id := by
    funext j; cases j <;> rfl
  rw [hh]
  cases c.code i <;> rfl

noncomputable def Block.machine [Fintype T] (c : Block T) (inp out : T) : Machine :=
  (finalProgram c out).lower (some c.start) (some inp)

/-- Literal binary-stack execution uses one final halt after the compiled block. -/
theorem Executes.machine [Fintype T] {o c n s} {inp out : T} {w : Word}
    (h : Executes o c (Function.update (fun _ => []) inp w) n s) :
    (c.machine inp out).execute o (n+1) w = some (s out) := by
  rw [Block.machine, Program.lower_execute]
  have hinit : Function.update (fun _ : Option T => []) (some inp) w =
      pack (Function.update (fun _ => []) inp w) := by
    rw [← update_pack]
    have h0 : pack (fun _ : T => []) = fun _ => [] := by
      funext j; cases j <;> rfl
    rw [h0]
  rw [hinit, h.sound (finalProgram c out) some none (interprets_final c out) 1]
  rfl

end Blocks
end HomHardness

#print axioms HomHardness.Blocks.Executes.sound
#print axioms HomHardness.Blocks.Executes.machine
