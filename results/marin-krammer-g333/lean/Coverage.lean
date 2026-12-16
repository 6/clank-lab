import Language

namespace Marin

-- The Hurwitz table uses 8 as the representative of the label 7 alias.
def dualLabel (a : Fin 9) : Fin 9 := if a = 7 then 8 else a

def dualAtom (a : Fin 9) : Factor := (false, dualLabel a)

def dualCoatom (a : Fin 9) : Factor := (true, dualLabel a)

-- Conjugation by δ on the right, x ↦ δ⁻¹ x δ. It also sends C_a to C_{ρ(a)}.
def dualRotateLabel (a : Fin 9) : Fin 9 :=
  if a = 0 then 8
  else if a = 1 then 5
  else if a = 2 then 6
  else if a = 3 then 4
  else if a = 4 then 3
  else if a = 5 then 1
  else if a = 6 then 2
  else 0

def dualRotate (x : Factor) : Factor := (x.1, dualRotateLabel x.2)

-- The triples in the checked Hurwitz orbit of (U,T,S).
private def dualTriples : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0,4,6), (0,5,4), (0,6,5), (1,0,6), (1,3,0), (1,6,3),
   (2,0,4), (2,1,0), (2,4,1), (3,0,5), (3,2,0), (3,5,2),
   (4,1,6), (4,6,8), (4,8,1), (5,2,4), (5,4,8), (5,8,2),
   (6,3,5), (6,5,8), (6,8,3), (8,1,3), (8,2,1), (8,3,2)]

def dualTriple (a b c : Fin 9) : Prop :=
  (dualLabel a, dualLabel b, dualLabel c) ∈ dualTriples

-- The larger left factor and any residual atom come from the listed starts.
def dualTransfer (x y : Factor) : Prop :=
  match x.1, y.1 with
  | false, false => ∃ c, dualTriple x.2 y.2 c
  | false, true => ∃ a b c, dualTriple x.2 a c ∧ dualTriple a b y.2
  | true, false => dualLabel x.2 = dualLabel y.2
  | true, true => ∃ b, dualTriple x.2 b y.2

-- Word indices are S, T₀, T₁, T₂. In particular T₂ = T⁻¹ U T is atom 3.
def dualGenerator (g : Fin 4) : Fin 9 := ⟨g.val, Nat.lt_trans g.isLt (by decide)⟩

-- Choose the two remaining letters of a starting triple for each generator.
private def dualComplement (g : Fin 4) : Fin 9 × Fin 9 :=
  if g = 0 then (4,6)
  else if g = 1 then (0,6)
  else if g = 2 then (1,0)
  else (2,0)

-- From xyz = δ, x⁻¹ = yzδ⁻¹. Sliding δ⁻¹ left conjugates by δ on
-- the left. Here that permutation is also dualRotateLabel (an involution).
def dualInverseSuffix (g : Fin 4) : List Factor :=
  let (b, c) := dualComplement g
  [dualAtom (dualRotateLabel b), dualAtom (dualRotateLabel c)]

/-- Local identities with the surrounding factors carried along. The sign
    bit is true for a positive generator. The coatom indexed by a is δa⁻¹. -/
structure Moves (ok : Factor → Factor → Prop)
    (normal : Word → Int → List Factor → Prop) : Prop where
  empty : normal [] 0 []
  append_pos : ∀ w j l (g : Fin 4), normal w j l →
    normal (w ++ [(g, true)]) j (l ++ [dualAtom (dualGenerator g)])
  append_neg : ∀ w j l (g : Fin 4), normal w j l →
    normal (w ++ [(g, false)]) (j - 1) (l.map dualRotate ++ dualInverseSuffix g)
  transfer_of_illegal : ∀ x y, ¬ ok x y → dualTransfer x y
  atom_atom : ∀ w j p s a b c, dualTriple a b c →
    normal w j (p ++ (false, a) :: (false, b) :: s) →
    normal w j (p ++ dualCoatom c :: s)
  atom_coatom : ∀ w j p s a b first rest c,
    dualTriple a first c → dualTriple first rest b →
    normal w j (p ++ (false, a) :: (true, b) :: s) →
    normal w j (p ++ dualCoatom c :: dualAtom rest :: s)
  coatom_atom : ∀ w j p s a b, dualLabel a = dualLabel b →
    normal w j (p ++ (true, a) :: (false, b) :: s) →
    normal w (j + 1) (p.map dualRotate ++ s)
  coatom_coatom : ∀ w j p s a b rest, dualTriple a rest b →
    normal w j (p ++ (true, a) :: (true, b) :: s) →
    normal w (j + 1) (p.map dualRotate ++ dualAtom rest :: s)

-- Every witness built below uses the eight representatives in the table.
def DualCanonical (l : List Factor) : Prop := ∀ x ∈ l, x.2 ≠ 7

private theorem dualLabel_ne_seven (a : Fin 9) : dualLabel a ≠ 7 := by
  unfold dualLabel
  split <;> simp_all

private theorem dualRotateLabel_ne_seven (a : Fin 9) : dualRotateLabel a ≠ 7 := by
  unfold dualRotateLabel
  repeat' first | split | decide

@[simp] private theorem canonical_nil : DualCanonical [] := by
  simp [DualCanonical]

@[simp] private theorem canonical_cons (x : Factor) (s : List Factor) :
    DualCanonical (x :: s) ↔ x.2 ≠ 7 ∧ DualCanonical s := by
  simp [DualCanonical, or_imp, forall_and]

@[simp] private theorem canonical_append (p s : List Factor) :
    DualCanonical (p ++ s) ↔ DualCanonical p ∧ DualCanonical s := by
  simp [DualCanonical, or_imp, forall_and]

@[simp] private theorem canonical_atom (a : Fin 9) : (dualAtom a).2 ≠ 7 :=
  dualLabel_ne_seven a

@[simp] private theorem canonical_coatom (a : Fin 9) : (dualCoatom a).2 ≠ 7 :=
  dualLabel_ne_seven a

private theorem canonical_rotate (p : List Factor) : DualCanonical (p.map dualRotate) := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact dualRotateLabel_ne_seven a.2

private theorem canonical_inverse_suffix (g : Fin 4) : DualCanonical (dualInverseSuffix g) := by
  cases hc : dualComplement g with
  | mk b c => simp [dualInverseSuffix, hc]

private theorem size_append (p s : List Factor) : size (p ++ s) = size p + size s := by
  induction p with
  | nil => simp [size]
  | cons x p ih => simp [size, ih, Nat.add_assoc]

private theorem size_rotate (p : List Factor) : size (p.map dualRotate) = size p := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [size, degree, dualRotate, ih]

-- At fixed total degree, the exponents mark boundaries by their distance
-- from the right. Extending the left factor moves a boundary right or
-- deletes it, so the binary number decreases.
private def boundaryScore : List Factor → Nat
  | [] => 0
  | _ :: s => 2 ^ size s + boundaryScore s

private theorem boundaryScore_prefix (p : List Factor) {l l' : List Factor}
    (hs : size l' = size l) (hb : boundaryScore l' < boundaryScore l) :
    boundaryScore (p ++ l') < boundaryScore (p ++ l) := by
  induction p with
  | nil => exact hb
  | cons x p ih =>
    simp only [List.cons_append, boundaryScore, size_append, hs]
    exact Nat.add_lt_add_left ih _

private theorem illegal_pair {ok : Factor → Factor → Prop} (l : List Factor)
    (h : ¬ Legal ok l) :
    ∃ p x y s, l = p ++ x :: y :: s ∧ ¬ ok x y := by
  induction l with
  | nil => exact False.elim (h trivial)
  | cons x l ih =>
    cases l with
    | nil => exact False.elim (h trivial)
    | cons y s =>
      by_cases hxy : ok x y
      · have ht : ¬ Legal ok (y :: s) := fun ht => h ⟨hxy, ht⟩
        obtain ⟨p, a, b, t, hp, hab⟩ := ih ht
        exact ⟨x :: p, a, b, t, congrArg (List.cons x) hp, hab⟩
      · exact ⟨[], x, y, s, rfl, hxy⟩

private def normalizationMeasure (l : List Factor) : Nat × Nat :=
  (size l, boundaryScore l)

private theorem lower_of_smaller {l l' : List Factor} (hs : size l' < size l) :
    Prod.Lex (· < ·) (· < ·) (normalizationMeasure l') (normalizationMeasure l) :=
  Prod.Lex.left _ _ hs

private theorem lower_of_transfer (p : List Factor) {l l' : List Factor}
    (hs : size l' = size l) (hb : boundaryScore l' < boundaryScore l) :
    Prod.Lex (· < ·) (· < ·)
      (normalizationMeasure (p ++ l')) (normalizationMeasure (p ++ l)) := by
  unfold normalizationMeasure
  rw [show size (p ++ l') = size (p ++ l) by simp only [size_append, hs]]
  exact Prod.Lex.right _ (boundaryScore_prefix p hs hb)

private theorem local_step {ok : Factor → Factor → Prop}
    {normal : Word → Int → List Factor → Prop} (h : Moves ok normal)
    {w : Word} {j : Int} {p s : List Factor} {x y : Factor}
    (hn : normal w j (p ++ x :: y :: s))
    (hc : DualCanonical (p ++ x :: y :: s)) (hi : ¬ ok x y) :
    ∃ j' l', normal w j' l' ∧ DualCanonical l' ∧
      Prod.Lex (· < ·) (· < ·) (normalizationMeasure l') (normalizationMeasure (p ++ x :: y :: s)) := by
  simp only [canonical_append, canonical_cons] at hc
  obtain ⟨hp, _, _, hs⟩ := hc
  have ht := h.transfer_of_illegal x y hi
  obtain ⟨_ | _, a⟩ := x
  all_goals obtain ⟨_ | _, b⟩ := y
  · obtain ⟨c, hc⟩ := ht
    refine ⟨j, p ++ dualCoatom c :: s, h.atom_atom w j p s a b c hc hn, by simp [hp, hs], ?_⟩
    apply lower_of_transfer p
    · simp [size, degree, dualCoatom] <;> omega
    · simp only [boundaryScore, size, degree, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_comm 1, Nat.pow_succ]
      have hpow := Nat.two_pow_pos (size s)
      omega
  · obtain ⟨first, rest, c, hc, hb⟩ := ht
    refine ⟨j, p ++ dualCoatom c :: dualAtom rest :: s,
      h.atom_coatom w j p s a b first rest c hc hb hn, by simp [hp, hs], ?_⟩
    apply lower_of_transfer p
    · simp [size, degree, dualAtom, dualCoatom] <;> omega
    · simp only [boundaryScore, size, degree, dualAtom, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_comm 1, Nat.add_comm 2]
      simp only [Nat.pow_succ]
      have hpow := Nat.two_pow_pos (size s)
      omega
  · refine ⟨j + 1, p.map dualRotate ++ s, h.coatom_atom w j p s a b ht hn,
      by simp [canonical_rotate, hs], ?_⟩
    apply lower_of_smaller
    simp [size_append, size_rotate, size, degree] <;> omega
  · obtain ⟨rest, hr⟩ := ht
    refine ⟨j + 1, p.map dualRotate ++ dualAtom rest :: s,
      h.coatom_coatom w j p s a b rest hr hn, by simp [canonical_rotate, hs], ?_⟩
    apply lower_of_smaller
    simp only [size_append, size_rotate, size, degree, dualAtom, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem legalize {ok : Factor → Factor → Prop}
    {normal : Word → Int → List Factor → Prop} (h : Moves ok normal)
    {w : Word} (j : Int) (l : List Factor) (hn : normal w j l)
    (hc : DualCanonical l) :
    ∃ j' l', normal w j' l' ∧ Legal ok l' ∧ DualCanonical l' := by
  classical
  by_cases hl : Legal ok l
  · exact ⟨j, l, hn, hl, hc⟩
  · obtain ⟨p, x, y, s, heq, hi⟩ := illegal_pair l hl
    rw [heq] at hn hc
    obtain ⟨j', l', hn', hc', hlt⟩ := local_step h hn hc hi
    exact legalize h j' l' hn' hc'
termination_by normalizationMeasure l
decreasing_by simpa only [heq] using hlt

theorem covers_canonical_of_moves {ok : Factor → Factor → Prop}
    {normal : Word → Int → List Factor → Prop} (h : Moves ok normal) :
    ∀ w, ∃ j l, normal w j l ∧ Legal ok l ∧ DualCanonical l := by
  have collect (v : Word) : ∃ j l, normal v.reverse j l ∧ DualCanonical l := by
    induction v with
    | nil => exact ⟨0, [], h.empty, canonical_nil⟩
    | cons letter v ih =>
      obtain ⟨j, l, hn, hc⟩ := ih
      obtain ⟨g, _ | _⟩ := letter
      · rw [List.reverse_cons]
        exact ⟨_, _, h.append_neg v.reverse j l g hn,
          (canonical_append _ _).mpr ⟨canonical_rotate l, canonical_inverse_suffix g⟩⟩
      · rw [List.reverse_cons]
        exact ⟨_, _, h.append_pos v.reverse j l g hn, by simp [hc]⟩
  intro w
  obtain ⟨j, l, hn, hc⟩ := collect w.reverse
  rw [List.reverse_reverse] at hn
  exact legalize h j l hn hc

theorem covers_of_moves {ok : Factor → Factor → Prop}
    {normal : Word → Int → List Factor → Prop} (h : Moves ok normal) : Covers ok normal := by
  intro w
  obtain ⟨j, l, hn, hl, _⟩ := covers_canonical_of_moves h w
  exact ⟨j, l, hn, hl⟩

end Marin
