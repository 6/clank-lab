import Hks.Limits

/-! The statements of the paper, with every definition written out. Letters are numbers.

Five letters, `Letter = Fin 5`, used by `s`:

| paper | `0` | `1` | `u` | `v` | `d` |
| ----- | --- | --- | --- | --- | --- |
| here  | `0` | `1` | `2` | `3` | `4` |

Four letters, `Fin 4`, used by `h` and, as the source, by `e`:

| paper | `0` | `1` | `a` | `b` |
| ----- | --- | --- | --- | --- |
| here  | `0` | `1` | `2` | `3` |

So `uvvu` is `[2, 3, 3, 2]` and `dvd` is `[4, 3, 4]`. -/

namespace Challenge

abbrev Letter := Fin 5
abbrev Substitution := Letter → List Letter

/-- `f^n(a)`. -/
def iterate {α : Type} (f : α → List α) : ℕ → α → List α
  | 0, a => [a]
  | n + 1, a => (f a).flatMap (iterate f n)

/-- `L(f)`, the factors of the words `f^n(a)`. -/
def Language (f : Substitution) : Set (List Letter) := {w | ∃ n a, w <:+: iterate f n a}

/-- The factor of length `n` at position `c` of a two-sided sequence. -/
def factor (x : ℤ → Letter) (c : ℤ) (n : ℕ) : List Letter :=
  (List.range n).map fun k : ℕ => x (c + k)

/-- `X_f`, the two-sided sequences all of whose finite factors are in `L(f)`. -/
def Subshift (f : Substitution) : Set (ℤ → Letter) := {x | ∀ c n, factor x c n ∈ Language f}

def Nonerasing (f : Substitution) : Prop := ∀ a, f a ≠ []

def Primitive (f : Substitution) : Prop := ∃ n, 0 < n ∧ ∀ a b, b ∈ iterate f n a

def Palindrome {α : Type} (w : List α) : Prop := w.reverse = w

/-- `x` contains arbitrarily long palindromes. -/
def Palindromic (x : ℤ → Letter) : Prop := ∀ N, ∃ c n, N ≤ n ∧ Palindrome (factor x c n)

/-- One palindrome `p` in front of every image, or behind every image. -/
def ExtendedClassP (f : Substitution) : Prop :=
  ∃ p, Palindrome p ∧ ∃ q : Substitution, (∀ a, Palindrome (q a)) ∧
    ((∀ a, f a = p ++ q a) ∨ (∀ a, f a = q a ++ p))

def Conjugate (f g : Substitution) : Prop :=
  ∃ c, (∀ a, c ++ f a = g a ++ c) ∨ (∀ a, f a ++ c = c ++ g a)

/-- The first `n` letters of a right-infinite word. -/
def initial {α : Type} (u : ℕ → α) (n : ℕ) : List α := (List.range n).map u

/-- `f(u) = u`. -/
def Fixes {α : Type} (f : α → List α) (u : ℕ → α) : Prop :=
  ∀ n, (initial u n).flatMap f = initial u ((initial u n).flatMap f).length

/-- The limits of the translates `T^(n_i) z` with `n_i → ∞`, where `(T z)(c) = z(c + 1)`.
Hof, Knill and Simon define the subshift of a primitive substitution as this set, for `z`
whose right half is fixed by a power of the substitution. -/
def Limits (z : ℤ → Letter) : Set (ℤ → Letter) :=
  {x | ∃ n : ℕ → ℕ, Filter.Tendsto n Filter.atTop Filter.atTop ∧
    ∀ c : ℤ, ∀ᶠ i in Filter.atTop, z (c + n i) = x c}

/-- The example: `0 ↦ (uvvu)^5 000 (uvvu)^5 0110`, `1 ↦ (dvd)^4 111 (dvd)^4 0110`,
`u ↦ 0`, `v ↦ 1`, `d ↦ 10`, with `u, v, d` written `2, 3, 4`. -/
def s : Substitution
  | 0 => (List.replicate 5 [2, 3, 3, 2]).flatten ++ [0, 0, 0] ++
      (List.replicate 5 [2, 3, 3, 2]).flatten ++ [0, 1, 1, 0]
  | 1 => (List.replicate 4 [4, 3, 4]).flatten ++ [1, 1, 1] ++
      (List.replicate 4 [4, 3, 4]).flatten ++ [0, 1, 1, 0]
  | 2 => [0]
  | 3 => [1]
  | 4 => [1, 0]

/-- `0 ↦ 10a^5 000 a^5 01`, `1 ↦ 10b^4 111 b^4 01`, `a ↦ 1001`, `b ↦ 10101`, with `a, b`
written `2, 3`. -/
def h : Fin 4 → List (Fin 4)
  | 0 => [1, 0, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 0, 1]
  | 1 => [1, 0, 3, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 1]
  | 2 => [1, 0, 0, 1]
  | 3 => [1, 0, 1, 0, 1]

/-- `0 ↦ 0`, `1 ↦ 1`, `a ↦ uvvu`, `b ↦ dvd`. -/
def e : Fin 4 → List Letter
  | 0 => [0]
  | 1 => [1]
  | 2 => [2, 3, 3, 2]
  | 3 => [4, 3, 4]

/-! ### Passing to the letters used in the proof

The proof names the letters by the constructors `z, o, u, v, d` of `HKS.X` and `i, j, a, b` of
`HKS.Y`. No statement below mentions these types. -/

private def toX : Letter → HKS.X
  | 0 => .z | 1 => .o | 2 => .u | 3 => .v | 4 => .d
private def ofX : HKS.X → Letter
  | .z => 0 | .o => 1 | .u => 2 | .v => 3 | .d => 4
private def ofY : HKS.Y → Fin 4
  | .i => 0 | .j => 1 | .a => 2 | .b => 3

private theorem toX_ofX (a : HKS.X) : toX (ofX a) = a := by cases a <;> rfl
private theorem ofX_toX (a : Letter) : ofX (toX a) = a := by revert a; decide
private theorem ofX_map (w : List HKS.X) : (w.map ofX).map toX = w := by
  simp [Function.comp_def, toX_ofX]
private theorem toX_map (w : List Letter) : (w.map toX).map ofX = w := by
  simp [Function.comp_def, ofX_toX]

section
variable {α β : Type} {f : α → List α} {g : β → List β} {φ : α → β}

private theorem flatMap_eq {γ δ : Type} {f : α → List γ} {g : β → List δ} {ψ : γ → δ}
    (H : ∀ a, g (φ a) = (f a).map ψ) (w : List α) :
    (w.map φ).flatMap g = (w.flatMap f).map ψ := by
  simp only [List.flatMap_map, List.map_flatMap, H]

private theorem iterate_eq (H : ∀ a, g (φ a) = (f a).map φ) (n : ℕ) (a : α) :
    iterate g n (φ a) = (iterate f n a).map φ := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [iterate, iterate, H, flatMap_eq ih]

private theorem fixes_map (H : ∀ a, g (φ a) = (f a).map φ) {u : ℕ → α} (hu : Fixes f u) :
    Fixes g fun n => φ (u n) := by
  intro n
  have e1 : ∀ m, initial (fun n => φ (u n)) m = (initial u m).map φ := fun m => by
    simp [initial, Function.comp_def]
  rw [e1, flatMap_eq H, List.length_map, e1, ← hu n]
end

private theorem it_eq {α : Type} (f : α → List α) (n : ℕ) (a : α) :
    HKS.it f n a = iterate f n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [iterate, HKS.it, funext ih]

/-- The substitution `f` on the letters of the proof. -/
private def tr (f : Substitution) : HKS.Rule := fun a => (f (ofX a)).map toX

private theorem tr_toX (f : Substitution) (a : Letter) : tr f (toX a) = (f a).map toX := by
  rw [tr, ofX_toX]

private theorem tr_it (f : Substitution) (n : ℕ) (a : Letter) :
    HKS.it (tr f) n (toX a) = (iterate f n a).map toX := by
  rw [it_eq, iterate_eq (tr_toX f)]

private theorem tr_iterate (f : Substitution) (n : ℕ) : tr (iterate f n) = HKS.it (tr f) n := by
  funext a; rw [← toX_ofX a, tr_toX, tr_it]

private theorem tr_s : tr s = HKS.s := by funext a; cases a <;> rfl

private theorem language_eq (f : Substitution) (w : List Letter) :
    w ∈ Language f ↔ HKS.legal (tr f) (w.map toX) := by
  simp only [Language, Set.mem_ofPred_eq, HKS.legal]
  constructor
  · rintro ⟨n, a, r, t, H⟩
    exact ⟨n, toX a, r.map toX, t.map toX, by rw [tr_it, ← H]; simp⟩
  · rintro ⟨n, a, r, t, H⟩
    refine ⟨n, ofX a, r.map ofX, t.map ofX, ?_⟩
    rw [← toX_ofX a, tr_it] at H
    have := congrArg (List.map ofX) H
    rw [toX_map] at this
    rw [this, List.map_append, List.map_append, toX_map]

private theorem factor_eq (x : ℤ → Letter) (c : ℤ) (n : ℕ) :
    (factor x c n).map toX = HKS.Proof.seg (fun i => toX (x i)) c n := by
  simp [factor, HKS.Proof.seg, Function.comp_def]

private theorem subshift_mem (f : Substitution) (x : ℤ → Letter) :
    x ∈ Subshift f ↔ HKS.Proof.Pt (tr f) fun i => toX (x i) := by
  simp only [Subshift, Set.mem_ofPred_eq, language_eq, factor_eq]; rfl

private theorem same_subshift {f : Substitution} (H : Subshift f = Subshift s) (x : ℤ → HKS.X) :
    HKS.Proof.Pt (tr f) x ↔ HKS.Proof.Pt HKS.s x := by
  have := subshift_mem f fun i => ofX (x i)
  rw [H, subshift_mem, tr_s] at this
  simpa only [toX_ofX] using this.symm

private theorem tr_ne {f : Substitution} (ne : Nonerasing f) : HKS.Proof.Nonerasing (tr f) :=
  fun a H => ne (ofX a) (List.map_eq_nil_iff.1 H)

private theorem same_language {f : Substitution} (ne : Nonerasing f)
    (H : Subshift f = Subshift s) (w : HKS.W) : HKS.legal (tr f) w ↔ HKS.legal HKS.s w :=
  HKS.Proof.language_of_subshift (tr f) (tr_ne ne) (same_subshift H) w

private theorem tr_pal {w : List Letter} (H : Palindrome w) : HKS.pal (w.map toX) := by
  rw [HKS.pal, ← List.map_reverse, H]

private theorem tr_class {f : Substitution} (H : ExtendedClassP f) : HKS.mirror (tr f) := by
  obtain ⟨p, hp, q, hq, H⟩ := H
  refine ⟨p.map toX, tr_pal hp, tr q, fun a => tr_pal (hq _), ?_⟩
  exact H.imp (fun H a => by simp [tr, H]) (fun H a => by simp [tr, H])

private theorem tr_prim {f : Substitution} (H : Primitive f) : HKS.prim (tr f) := by
  obtain ⟨n, hn, H⟩ := H
  refine ⟨n, hn, fun a b => ?_⟩
  rw [← toX_ofX a, tr_it, ← toX_ofX b]
  exact List.mem_map_of_mem (H _ _)

/-! ### The statements -/

/-- Proposition 1. The subshift in the sense of Hof, Knill and Simon is `Subshift f`. -/
theorem limits : ∀ f, Primitive f → ∀ (k : ℕ) (z : ℤ → Letter), 0 < k →
    Fixes (iterate f k) (fun n : ℕ => z n) → Limits z = Subshift f := by
  intro f hf k z hk hz
  have hz' : HKS.Proof.Fixes (HKS.it (tr f) k) fun n : ℕ => toX (z n) := by
    rw [← tr_iterate]; exact fixes_map (tr_toX _) hz
  have inj : ∀ {a b : Letter}, toX a = toX b ↔ a = b := fun {a b} =>
    ⟨fun H => by rw [← ofX_toX a, H, ofX_toX], congrArg toX⟩
  ext x
  rw [subshift_mem, ← HKS.Proof.limits_iff (z := fun i => toX (z i)) (tr_prim hf) hk hz']
  simp only [Limits, Set.mem_ofPred_eq, inj]

private theorem power {f g : Substitution} {m : ℕ} (ne : Nonerasing f) (hm : 0 < m)
    (hc : Conjugate (iterate f m) g) (hp : ExtendedClassP g) :
    Language f ≠ Language s ∧ Subshift f ≠ Subshift s := by
  obtain ⟨c, hc⟩ := hc
  have hc' : (∀ l, c.map toX ++ HKS.it (tr f) m l = tr g l ++ c.map toX) ∨
      (∀ l, HKS.it (tr f) m l ++ c.map toX = c.map toX ++ tr g l) := by
    rw [← tr_iterate]
    exact hc.imp (fun H a => by simp only [tr, ← List.map_append, H])
      (fun H a => by simp only [tr, ← List.map_append, H])
  have key : Subshift f ≠ Subshift s := fun H =>
    HKS.Proof.S3_powerConjugate
      ⟨tr f, tr g, m, c.map toX, tr_ne ne, hm, tr_class hp, hc', same_language ne H⟩
  exact ⟨fun H => key (by simp only [Subshift, H]), key⟩

private theorem primitive_ne {f : Substitution} (hf : Primitive f) : Nonerasing f :=
  fun a H => HKS.Proof.prim_ne (tr_prim hf) (toX a) (by rw [tr_toX, H]; rfl)

private theorem primitive_s : Primitive s := by
  obtain ⟨n, hn, H⟩ := HKS.primitive
  refine ⟨n, hn, fun a b => ?_⟩
  have := H (toX a) (toX b)
  rw [← tr_s, tr_it] at this
  simpa [toX_map, ofX_toX] using List.mem_map_of_mem (f := ofX) this

/-- Theorem 2. -/
theorem main :
    (Primitive s ∧ (Subshift s).Nonempty ∧ ∀ x ∈ Subshift s, Palindromic x) ∧
    (¬ ∃ f, Primitive f ∧ ExtendedClassP f ∧ Subshift f = Subshift s) ∧
    (∀ f g m, Nonerasing f → 0 < m → Conjugate (iterate f m) g → ExtendedClassP g →
      Language f ≠ Language s ∧ Subshift f ≠ Subshift s) ∧
    (∀ f, Nonerasing f → ExtendedClassP f →
      (∀ w ∈ Language s, w.flatMap f ∈ Language s) → ∀ a, (f a).length = 1) := by
  refine ⟨⟨primitive_s, ?_, ?_⟩, ?_, fun f g m ne hm hc hp => power ne hm hc hp, ?_⟩
  · obtain ⟨x, hx⟩ := HKS.Proof.point_exists
    exact ⟨fun i => ofX (x i), by simpa only [subshift_mem, tr_s, toX_ofX] using hx⟩
  · intro x hx N
    rw [subshift_mem, tr_s] at hx
    obtain ⟨w, hw, hp, hl⟩ := HKS.longPal N
    obtain ⟨c, hc⟩ := HKS.Proof.occurs hx w hw
    refine ⟨c, w.length, hl, ?_⟩
    rw [← factor_eq] at hc
    rw [Palindrome, ← toX_map (factor x c w.length), hc, ← List.map_reverse, hp]
  · rintro ⟨f, hf, hp, H⟩
    exact (power (m := 1) (primitive_ne hf) one_pos
      ⟨[], .inl fun a => by simp [iterate]⟩ hp).2 H
  · intro f ne hp keep a
    have keep' : HKS.Proof.Keeps (tr f) := fun w hw => by
      have := keep (w.map ofX) (by rwa [language_eq, tr_s, ofX_map])
      rwa [language_eq, tr_s, ← flatMap_eq (tr_toX f), ofX_map] at this
    simpa [tr_toX] using HKS.Proof.S1_strong (tr f) (tr_ne ne) (tr_class hp) keep' (toX a)

/-- Proposition 3. -/
theorem fixed_words :
    (∃ u : ℕ → Letter, u 0 = 0 ∧ Fixes (iterate s 2) u ∧
      ∀ w, w ∈ Language s ↔ ∃ n, w <:+: initial u n) ∧
    (∀ l, Palindrome (h l)) ∧ (∀ l, Palindrome (e l)) ∧
    ∃ v : ℕ → Fin 4, Fixes h v ∧ ∀ w, w ∈ Language s ↔ ∃ n, w <:+: (initial v n).flatMap e := by
  have hs : ∀ a, s (ofX a) = (HKS.s a).map ofX := by rintro ⟨⟩ <;> rfl
  have hh : ∀ a, h (ofY a) = (HKS.h a).map ofY := by rintro ⟨⟩ <;> rfl
  have he : ∀ a, e (ofY a) = (HKS.e a).map ofX := by rintro ⟨⟩ <;> rfl
  have infix_iff : ∀ (w : List Letter) (t : HKS.W), w.map toX <:+: t ↔ w <:+: t.map ofX :=
    fun w t => ⟨fun H => by simpa only [toX_map] using H.map ofX,
      fun H => by simpa only [ofX_map] using H.map toX⟩
  refine ⟨?_, by unfold Palindrome; decide, by unfold Palindrome; decide, ?_⟩
  · obtain ⟨u, h0, h1, h2⟩ := HKS.Proof.s_ray
    refine ⟨fun n => ofX (u n), by simp only [h0]; rfl, ?_, fun w => ?_⟩
    · refine fixes_map (f := HKS.it HKS.s 2) (fun a => ?_) h1
      rw [iterate_eq hs, it_eq]
    · rw [language_eq, tr_s, h2]
      refine exists_congr fun n => ?_
      rw [infix_iff]
      simp [initial, HKS.Proof.pre, Function.comp_def]
  · obtain ⟨-, -, v, h1, h2⟩ := HKS.Proof.two_maps
    refine ⟨fun n => ofY (v n), fixes_map hh h1, fun w => ?_⟩
    rw [language_eq, tr_s, h2]
    refine exists_congr fun n => ?_
    rw [infix_iff, ← flatMap_eq he]
    simp [initial, HKS.Proof.pre, Function.comp_def]

/-! ### Two small checks of the definitions, and the axioms -/

/-- The definition of the class accepts the Thue–Morse square on two of the letters. -/
example : ExtendedClassP fun
    | 0 => [0, 1, 1, 0]
    | 1 => [1, 0, 0, 1]
    | a => [a] :=
  ⟨[], rfl, _, by unfold Palindrome; decide, .inl fun a => rfl⟩

/-- The example itself is not in the class. -/
example : ¬ ExtendedClassP s := fun H =>
  main.2.1 ⟨s, main.1.1, H, rfl⟩

/-- info: 'Challenge.limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms limits

/-- info: 'Challenge.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main

/-- info: 'Challenge.fixed_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixed_words

end Challenge
