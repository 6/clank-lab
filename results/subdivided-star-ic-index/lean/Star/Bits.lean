import Star.Interval

namespace Spider

/-- A bit at x records the sum x. -/
def addChoices (m u v : Nat) : Nat := m ||| (m <<< u) ||| (m <<< v)

theorem addChoices_bit {m u v x} :
    (addChoices m u v).testBit x = true ↔
      m.testBit x = true ∨ (∃ y, m.testBit y = true ∧ x = y+u) ∨
        ∃ y, m.testBit y = true ∧ x = y+v := by
  simp only [addChoices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((h | ⟨hu,h⟩) | ⟨hv,h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨x-u,h,by omega⟩)
    · exact Or.inr (Or.inr ⟨x-v,h,by omega⟩)
  · rintro (h | ⟨y,hy,eq⟩ | ⟨y,hy,eq⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨by omega, by simpa [show x-u = y by omega] using hy⟩)
    · exact Or.inr ⟨by omega, by simpa [show x-v = y by omega] using hy⟩

def sumBits : List Arm → Nat
  | [] => 1
  | (a,b)::A => addChoices (sumBits A) a (a+b)

theorem sumBits_spec {A x} : (sumBits A).testBit x = true ↔ offsets 1 A x := by
  induction A generalizing x with
  | nil =>
    change (2^0 : Nat).testBit x = true ↔ x < 1
    simp only [Nat.testBit_two_pow, decide_eq_true_eq]
    omega
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    simp only [sumBits, addChoices_bit, ih, offsets]
    constructor
    · rintro (hu | ⟨u,hu,e⟩ | ⟨u,hu,e⟩)
      · exact ⟨x,hu,Or.inl rfl⟩
      · exact ⟨u,hu,Or.inr (Or.inl e)⟩
      · exact ⟨u,hu,Or.inr (Or.inr (by omega))⟩
    · rintro ⟨u,hu,rfl | e | e⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl ⟨u,hu,e⟩)
      · exact Or.inr (Or.inr ⟨u,hu,by omega⟩)

def armBits (a b : Nat) : Nat := (2^a) ||| (2^b) ||| (2^(a+b))

theorem armBits_spec {a b x} : (armBits a b).testBit x = true ↔ x ∈ diffs (a,b) := by
  simp only [armBits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    diffs, List.mem_cons, List.not_mem_nil, or_false]
  omega

def outsideBits : List Arm → Nat
  | [] => 0
  | (a,b)::A => armBits a b ||| outsideBits A

theorem outsideBits_spec {A x} : (outsideBits A).testBit x = true ↔ outside A x := by
  induction A with
  | nil => simp [outsideBits, outside]
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    simp only [outsideBits, Nat.testBit_or, Bool.or_eq_true, armBits_spec, ih, outside_iff,
      List.mem_cons]
    constructor
    · rintro (h | ⟨p,hp,hd⟩)
      · exact ⟨(a,b),Or.inl rfl,h⟩
      · exact ⟨p,Or.inr hp,hd⟩
    · rintro ⟨p,rfl | hp,hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨p,hp,hd⟩

theorem coversBits_spec {A c x} :
    (outsideBits A ||| (sumBits A <<< c)).testBit x = true ↔
      outside A x ∨ ∃ t, offsets 1 A t ∧ x = c+t := by
  simp only [Nat.testBit_or, Bool.or_eq_true, outsideBits_spec, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq, sumBits_spec]
  constructor
  · rintro (h | ⟨hc,hh⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x-c,hh,by omega⟩
  · rintro (h | ⟨t,ht,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega,by simpa using ht⟩

theorem coverBit {c A x} (h : covers 1 c A) (hx : 0 < x) (hle : x ≤ c+weight A) :
    (outsideBits A ||| (sumBits A <<< c)).testBit x = true := by
  apply coversBits_spec.mpr
  have hh := h.2.2 x hx (by simpa using hle)
  rcases hh with h₀ | h₁ | h₂
  · omega
  · exact Or.inl h₁
  · exact Or.inr h₂

def DisjointDifferences (A : List Arm) : Prop :=
  ∀ p q B, A.Perm (p::q::B) → ∀ x ∈ diffs p, x ∉ diffs q

def NoAdditiveTriple (A : List Arm) : Prop :=
  ∀ p q r B, A.Perm (p::q::r::B) →
    ∀ x ∈ diffs p, ∀ y ∈ diffs q, ∀ z ∈ diffs r, x+y ≠ z

theorem disjoint_of_bad {A c} (hn : 4 ≤ A.length) (bad : Bad 1 c A) :
    DisjointDifferences A := by
  intro p q B pm x hx hy
  obtain ⟨u,v,hh,eq⟩ := two_pair hx hy
  have e : u = v := by omega
  subst v
  have h := loss_bound_one (A := [p,q]) (B := B) ((bad_perm pm).mp bad) hh
  have len := pm.length_eq
  simp only [List.length_cons, List.length_append, List.length_nil] at len h
  have hp := pow_two B.length (by omega)
  omega

theorem no_triple_of_bad {A c} (hn : 6 ≤ A.length) (bad : Bad 1 c A) :
    NoAdditiveTriple A := by
  intro p q r B pm x hx y hy z hz eq
  obtain ⟨u,hh⟩ := three_pair hx hy hz eq
  have h := loss_bound_one (A := [p,q,r]) (B := B) ((bad_perm pm).mp bad) hh
  have len := pm.length_eq
  simp only [List.length_cons, List.length_append, List.length_nil] at len h
  have hp := pow_three B.length (by omega)
  omega

theorem weight_lower {A : List Arm} (h : ∀ p ∈ A, 0 < p.1 ∧ 0 < p.2) :
    2*A.length ≤ weight A := by
  induction A with
  | nil => decide
  | cons p A ih =>
    have hp := h p (by simp)
    have hA := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    cases p
    simp only [weight, List.length_cons] at *
    omega

end Spider
