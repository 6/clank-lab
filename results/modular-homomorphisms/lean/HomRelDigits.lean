import HomDigits
import HomTransfer

open HomTransfer HomDigits
open scoped BigOperators

namespace HomRelDigits

variable {σ : Signature} {X : Type*} {α : Type*} {n b : ℕ}

/-- A pin relation allows a vertex to have several prescribed values. -/
def RelPinned (S : Relations σ X) (T : Relations σ α) (pins : X → α → Prop) :=
  {f : X → α // Preserves S T f ∧ ∀ q x, pins q x → f q = x}

def PinConsistent (pins : X → α → Prop) : Prop :=
  ∀ q x y, pins q x → pins q y → x = y

def pinDomain (pins : X → α → Prop) : Set X := {q | ∃ x, pins q x}

/-- A consistent pin relation gives an ordinary partial pin on its domain. -/
noncomputable def selectPin (pins : X → α → Prop) (q : pinDomain pins) : α :=
  Classical.choose q.property

theorem selectPin_spec (pins : X → α → Prop) (q : pinDomain pins) :
    pins q.val (selectPin pins q) :=
  Classical.choose_spec q.property

noncomputable def relPinnedEquiv (S : Relations σ X) (T : Relations σ α)
    (pins : X → α → Prop) (h : PinConsistent pins) :
    RelPinned S T pins ≃ PinnedHom S T (selectPin pins) where
  toFun f := ⟨f.val, f.property.1, fun q => f.property.2 _ _ (selectPin_spec pins q)⟩
  invFun f := ⟨f.val, f.property.1, by
    intro q x hx
    let d : pinDomain pins := ⟨q, ⟨x, hx⟩⟩
    exact (f.property.2 d).trans (h q _ x (selectPin_spec pins d) hx)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem no_relPinned_of_conflict (S : Relations σ X) (T : Relations σ α)
    (pins : X → α → Prop) (h : ¬PinConsistent pins) : IsEmpty (RelPinned S T pins) :=
  ⟨fun f => h (fun q x y hx hy => (f.property.2 q x hx).symm.trans (f.property.2 q y hy))⟩

/-- Send a legal pinned query when its pin values agree, and return zero for a conflict. -/
noncomputable def queryAnswer (S : Relations σ X) (T : Relations σ α)
    (pins : X → α → Prop) (p : ℕ) : ℕ := by
  classical
  exact if PinConsistent pins then Nat.card (PinnedHom S T (selectPin pins)) % p else 0

theorem queryAnswer_eq (S : Relations σ X) (T : Relations σ α)
    (pins : X → α → Prop) (p : ℕ) :
    queryAnswer S T pins p = Nat.card (RelPinned S T pins) % p := by
  classical
  unfold queryAnswer
  split
  next h => rw [Nat.card_congr (relPinnedEquiv S T pins h)]
  next h =>
    letI := no_relPinned_of_conflict S T pins h
    rw [Nat.card_congr (Equiv.equivPEmpty.{1} (RelPinned S T pins))]
    simp

variable {P : Set (Fin n)}
variable [LinearOrder α]

noncomputable def solutions [Fintype α] (S : Relations σ (Fin n)) (T : Relations σ α)
    (pin : P → α) : Finset (Lex (Fin n → α)) := by
  classical
  letI : Fintype (Lex (Fin n → α)) := inferInstanceAs (Fintype (Fin n → α))
  exact Finset.univ.filter (fun f => Preserves S T (ofLex f) ∧ ∀ x : P, ofLex f x.val = pin x)

theorem mem_solutions [Fintype α] (S : Relations σ (Fin n)) (T : Relations σ α)
    (pin : P → α) (f : Fin n → α) :
    toLex f ∈ solutions S T pin ↔ Preserves S T f ∧ ∀ x : P, f x.val = pin x := by
  classical
  simp [solutions]

noncomputable def solutionsEquiv [Fintype α] (S : Relations σ (Fin n)) (T : Relations σ α)
    (pin : P → α) : ↥(solutions S T pin) ≃ PinnedHom S T pin where
  toFun f := ⟨ofLex f.val, (mem_solutions S T pin _).mp f.property⟩
  invFun f := ⟨toLex f.val, (mem_solutions S T pin _).mpr f.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem solutions_card [Fintype α] (S : Relations σ (Fin n)) (T : Relations σ α)
    (pin : P → α) : (solutions S T pin).card = Nat.card (PinnedHom S T pin) := by
  classical
  rw [← Nat.card_congr (solutionsEquiv S T pin), Nat.card_eq_fintype_card, Fintype.card_coe]

abbrev QueryVertices (guess : Fin b → DifferenceGuess α n) := Quot (PrefixEq guess)

def copyMap (guess : Fin b → DifferenceGuess α n) (i : Fin (b + 1)) (x : Fin n) :
    QueryVertices guess :=
  Quot.mk (PrefixEq guess) (i, x)

/-- Push each relation row from each copy to the quotient, keeping its argument order. -/
def queryRelations (S : Relations σ (Fin n)) (guess : Fin b → DifferenceGuess α n) :
    Relations σ (QueryVertices guess) :=
  fun r t => ∃ i row, S r row ∧ t = copyMap guess i ∘ row

theorem preserves_queryRelations_iff (S : Relations σ (Fin n)) (T : Relations σ α)
    (guess : Fin b → DifferenceGuess α n) (f : QueryVertices guess → α) :
    Preserves (queryRelations S guess) T f ↔ ∀ i, Preserves S T (f ∘ copyMap guess i) := by
  constructor
  · intro h i r row hr
    exact h r (copyMap guess i ∘ row) ⟨i, row, hr, rfl⟩
  · intro h r row hr
    obtain ⟨i, source, hs, rfl⟩ := hr
    exact h i r source hs

/-- Push up the input pins and add the two ordered pins for every adjacent pair of copies. -/
def queryPins (pin : P → α) (guess : Fin b → DifferenceGuess α n)
    (q : QueryVertices guess) (x : α) : Prop :=
  (∃ (i : Fin (b + 1)) (v : P), q = copyMap guess i v.val ∧ x = pin v) ∨
  (∃ i : Fin b, q = copyMap guess i.castSucc (guess i).coordinate ∧ x = (guess i).low) ∨
  (∃ i : Fin b, q = copyMap guess i.succ (guess i).coordinate ∧ x = (guess i).high)

theorem queryPins_iff (pin : P → α) (guess : Fin b → DifferenceGuess α n)
    (f : QueryVertices guess → α) :
    (∀ q x, queryPins pin guess q x → f q = x) ↔
    (∀ i v, f (copyMap guess i v.val) = pin v) ∧
    (∀ i, f (copyMap guess i.castSucc (guess i).coordinate) = (guess i).low ∧
      f (copyMap guess i.succ (guess i).coordinate) = (guess i).high) := by
  constructor
  · intro h
    exact ⟨fun i v => h _ _ (Or.inl ⟨i, v, rfl, rfl⟩), fun i =>
      ⟨h _ _ (Or.inr (Or.inl ⟨i, rfl, rfl⟩)), h _ _ (Or.inr (Or.inr ⟨i, rfl, rfl⟩))⟩⟩
  · intro h q x hx
    rcases hx with ⟨i, v, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · exact h.1 i v
    · exact (h.2 i).1
    · exact (h.2 i).2

/-- The maps counted in the combinatorial quotient are exactly the relational query maps. -/
def quotientSolutionsEquiv [Fintype α] (S : Relations σ (Fin n)) (T : Relations σ α)
    (pin : P → α) (guess : Fin b → DifferenceGuess α n) :
    QuotientSolutions (solutions S T pin) guess ≃
      RelPinned (queryRelations S guess) T (queryPins pin guess) where
  toFun f := ⟨f.val,
    (preserves_queryRelations_iff S T guess _).mpr (fun i =>
      ((mem_solutions S T pin _).mp (f.property.1 i)).1),
    (queryPins_iff pin guess _).mpr ⟨fun i =>
      ((mem_solutions S T pin _).mp (f.property.1 i)).2, f.property.2⟩⟩
  invFun f := ⟨f.val, fun i => (mem_solutions S T pin _).mpr
    ⟨(preserves_queryRelations_iff S T guess _).mp f.property.1 i,
      ((queryPins_iff pin guess _).mp f.property.2).1 i⟩,
    ((queryPins_iff pin guess _).mp f.property.2).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

instance (guess : Fin b → DifferenceGuess α n) : Finite (QueryVertices guess) :=
  Finite.of_surjective (Quot.mk (PrefixEq guess)) Quot.mk_surjective

theorem queryVertices_card_le (guess : Fin b → DifferenceGuess α n) :
    Nat.card (QueryVertices guess) ≤ (b + 1) * n := by
  simpa [Nat.card_prod] using
    (Nat.card_le_card_of_surjective (Quot.mk (PrefixEq guess)) Quot.mk_surjective)


instance [Finite α] : Finite (DifferenceGuess α n) :=
  Finite.of_injective (fun g : DifferenceGuess α n => (g.coordinate, g.low, g.high))
    (by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
      cases h
      rfl)

noncomputable instance [Finite α] : Fintype (DifferenceGuess α n) :=
  Fintype.ofFinite _

instance [Finite α] (s : Finset (Lex (Fin n → α))) (guess : Fin b → DifferenceGuess α n) :
    Finite (QuotientSolutions s guess) := by
  unfold QuotientSolutions
  infer_instance

theorem guesses_card_le [Fintype α] :
    Fintype.card (Fin b → DifferenceGuess α n) ≤ (n * Fintype.card α ^ 2) ^ b := by
  classical
  rw [Fintype.card_fun, Fintype.card_fin]
  apply Nat.pow_le_pow_left
  simpa [Fintype.card_prod, pow_two] using
    (Fintype.card_le_of_injective
      (fun g : DifferenceGuess α n => (g.coordinate, g.low, g.high))
      (by
        rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
        cases h
        rfl))

/-- The total of all legal query answers for one digit, reduced modulo the prime. -/
noncomputable def oracleDigit [Fintype α] (S : Relations σ (Fin n)) (T : Relations σ α)
    (pin : P → α) (p j : ℕ) : ℕ := by
  classical
  exact (∑ guess : Fin (p ^ j - 1) → DifferenceGuess α n,
    queryAnswer (queryRelations S guess) T (queryPins pin guess) p) % p

theorem oracleDigit_eq [Fintype α] (S : Relations σ (Fin n)) (T : Relations σ α)
    (pin : P → α) (p j : ℕ) (hp : p.Prime) :
    oracleDigit S T pin p j = Nat.card (PinnedHom S T pin) / p ^ j % p := by
  classical
  have h := card_quotientSolutions_digit (solutions S T pin) p j hp
  rw [Nat.card_sigma, Nat.cast_sum, solutions_card] at h
  have hcast :
      (oracleDigit S T pin p j : ZMod p) =
        ((Nat.card (PinnedHom S T pin) / p ^ j % p : ℕ) : ZMod p) := by
    unfold oracleDigit
    rw [ZMod.natCast_mod, Nat.cast_sum]
    refine (Finset.sum_congr rfl (fun guess _ => ?_)).trans h
    rw [queryAnswer_eq, ZMod.natCast_mod, Nat.card_congr (quotientSolutionsEquiv S T pin guess)]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast |>.trans (Nat.mod_mod _ _) |>
    fun h' => (Nat.mod_mod _ _).symm.trans h'

private theorem next_mod_pow (N p a : ℕ) :
    N % p ^ (a + 1) = N % p ^ a + p ^ a * (N / p ^ a % p) := by
  rw [pow_succ]
  have h := Nat.mod_add_div (N % (p ^ a * p)) (p ^ a)
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at h
  exact h.symm

/-- Reconstruct the residue modulo a prime power from the residue of each digit query. -/
noncomputable def reconstruct [Fintype α] (S : Relations σ (Fin n)) (T : Relations σ α)
    (pin : P → α) (p a : ℕ) : ℕ :=
  ∑ j ∈ Finset.range a, p ^ j * oracleDigit S T pin p j

theorem reconstruct_eq [Fintype α] (S : Relations σ (Fin n)) (T : Relations σ α)
    (pin : P → α) (p a : ℕ) (hp : p.Prime) :
    reconstruct S T pin p a = Nat.card (PinnedHom S T pin) % p ^ a := by
  induction a with
  | zero => simp [reconstruct, Nat.mod_one]
  | succ a ih =>
    rw [next_mod_pow, ← ih, reconstruct, Finset.sum_range_succ, oracleDigit_eq S T pin p a hp]
    rfl

/-- Reconstruct with an arbitrary input pin relation, including an immediate conflict. -/
noncomputable def reconstructRel [Fintype α] (S : Relations σ (Fin n)) (T : Relations σ α)
    (pins : Fin n → α → Prop) (p a : ℕ) : ℕ := by
  classical
  exact if PinConsistent pins then reconstruct S T (selectPin pins) p a else 0

theorem reconstructRel_eq [Fintype α] (S : Relations σ (Fin n)) (T : Relations σ α)
    (pins : Fin n → α → Prop) (p a : ℕ) (hp : p.Prime) :
    reconstructRel S T pins p a = Nat.card (RelPinned S T pins) % p ^ a := by
  classical
  unfold reconstructRel
  split
  next h => rw [reconstruct_eq S T (selectPin pins) p a hp,
    Nat.card_congr (relPinnedEquiv S T pins h)]
  next h =>
    letI := no_relPinned_of_conflict S T pins h
    rw [Nat.card_congr (Equiv.equivPEmpty.{1} (RelPinned S T pins))]
    simp


/-- An oracle accepting a finite relational source and a genuine partial pin. -/
abbrev PinnedOracle (σ : Signature) (α : Type*) :=
  (Y : Type) → [Finite Y] → (R : Relations σ Y) → {Q : Set Y} → (Q → α) → ℕ

/-- Oracle correctness is a congruence, so its answers need not be canonical residues. -/
def OracleCorrect (T : Relations σ α) (p : ℕ) (oracle : PinnedOracle σ α) : Prop :=
  ∀ (Y : Type) [Finite Y] (R : Relations σ Y) (Q : Set Y) (pin : Q → α),
    oracle Y R pin ≡ Nat.card (PinnedHom R T pin) [MOD p]

/-- A conflicting query contributes zero; a consistent query calls the pinned oracle once. -/
noncomputable def queryAnswerWith (p : ℕ) (oracle : PinnedOracle σ α)
    {Y : Type} [Finite Y] (R : Relations σ Y) (pins : Y → α → Prop) : ℕ := by
  classical
  exact if PinConsistent pins then oracle Y R (selectPin pins) % p else 0

omit [LinearOrder α] in
theorem queryAnswerWith_eq (T : Relations σ α) (p : ℕ) (oracle : PinnedOracle σ α)
    (h : OracleCorrect T p oracle) {Y : Type} [Finite Y] (R : Relations σ Y)
    (pins : Y → α → Prop) :
    queryAnswerWith p oracle R pins = queryAnswer R T pins p := by
  classical
  unfold queryAnswerWith queryAnswer
  split
  next hc => simpa only [if_pos hc] using h Y R (pinDomain pins) (selectPin pins)
  next => rfl

/-- Reconstruct using the supplied oracle only on legal quotient-source pins. -/
noncomputable def reconstructWith [Fintype α] (oracle : PinnedOracle σ α)
    (S : Relations σ (Fin n)) (pin : P → α) (p a : ℕ) : ℕ := by
  classical
  exact ∑ j ∈ Finset.range a, p ^ j *
    ((∑ guess : Fin (p ^ j - 1) → DifferenceGuess α n,
      queryAnswerWith p oracle (queryRelations S guess) (queryPins pin guess)) % p)

/-- The query expression returns the original pinned count modulo every prime power. -/
theorem reconstructWith_eq [Fintype α] (oracle : PinnedOracle σ α)
    (S : Relations σ (Fin n)) (T : Relations σ α) (pin : P → α)
    (p a : ℕ) (hp : p.Prime) (h : OracleCorrect T p oracle) :
    reconstructWith oracle S pin p a = Nat.card (PinnedHom S T pin) % p ^ a := by
  rw [← reconstruct_eq S T pin p a hp]
  unfold reconstructWith reconstruct oracleDigit
  congr 1
  funext j
  congr 2
  exact Finset.sum_congr rfl (fun _ _ => queryAnswerWith_eq T p oracle h _ _)

/-- An arbitrary input pin assignment relation can be rejected before any oracle call. -/
noncomputable def reconstructRelWith [Fintype α] (oracle : PinnedOracle σ α)
    (S : Relations σ (Fin n)) (pins : Fin n → α → Prop) (p a : ℕ) : ℕ := by
  classical
  exact if PinConsistent pins then reconstructWith oracle S (selectPin pins) p a else 0

theorem reconstructRelWith_eq [Fintype α] (oracle : PinnedOracle σ α)
    (S : Relations σ (Fin n)) (T : Relations σ α) (pins : Fin n → α → Prop)
    (p a : ℕ) (hp : p.Prime) (h : OracleCorrect T p oracle) :
    reconstructRelWith oracle S pins p a = Nat.card (RelPinned S T pins) % p ^ a := by
  rw [← reconstructRel_eq S T pins p a hp]
  unfold reconstructRelWith reconstructRel
  split
  next =>
    rw [reconstructWith_eq oracle S T (selectPin pins) p a hp h,
      reconstruct_eq S T (selectPin pins) p a hp]
  next => rfl


omit [LinearOrder α] in
theorem oracleCorrect_of_dvd (T : Relations σ α) (p q : ℕ)
    (oracle : PinnedOracle σ α) (hd : p ∣ q) (h : OracleCorrect T q oracle) :
    OracleCorrect T p oracle :=
  fun Y _ R Q pin => (h Y R Q pin).of_dvd hd

/-- Oracle correctness at the requested prime power itself suffices. -/
theorem reconstructWith_eq_of_primePowerOracle [Fintype α] (oracle : PinnedOracle σ α)
    (S : Relations σ (Fin n)) (T : Relations σ α) (pin : P → α)
    (p a : ℕ) (hp : p.Prime) (h : OracleCorrect T (p ^ a) oracle) :
    reconstructWith oracle S pin p a = Nat.card (PinnedHom S T pin) % p ^ a := by
  cases a with
  | zero => simp [reconstructWith, Nat.mod_one]
  | succ a =>
    apply reconstructWith_eq oracle S T pin p (a + 1) hp
    apply oracleCorrect_of_dvd T p (p ^ (a + 1)) oracle _ h
    rw [pow_succ]
    exact dvd_mul_left p _

/-- Exactly one guess table is used for the units digit, which has no adjacent copies. -/
theorem units_guess_card [Fintype α] (p : ℕ) :
    Fintype.card (Fin (p ^ 0 - 1) → DifferenceGuess α n) = 1 := by
  classical
  simp [Fintype.card_fun]

/-- Transport the source rows along a labeling of its finite vertex set. -/
def labelRelations (S : Relations σ X) (e : Fin n ≃ X) : Relations σ (Fin n) :=
  fun r row => S r (e ∘ row)

def labelPin {D : Set X} (e : Fin n ≃ X) (pin : D → α) : (e ⁻¹' D : Set (Fin n)) → α :=
  fun x => pin ⟨e x.val, x.property⟩

def labelPinnedEquiv (S : Relations σ X) (T : Relations σ α) (e : Fin n ≃ X)
    {D : Set X} (pin : D → α) : PinnedHom S T pin ≃ PinnedHom (labelRelations S e) T (labelPin e pin) where
  toFun f := ⟨f.val ∘ e,
    fun r row hr => f.property.1 r (e ∘ row) hr,
    fun x => f.property.2 ⟨e x.val, x.property⟩⟩
  invFun f := ⟨f.val ∘ e.symm, by
    intro r row hr
    have hrow : labelRelations S e r (e.symm ∘ row) := by
      simpa [labelRelations, Function.comp_def] using hr
    exact f.property.1 r (e.symm ∘ row) hrow, by
    intro x
    let q : (e ⁻¹' D : Set (Fin n)) := ⟨e.symm x.val, by
      change e (e.symm x.val) ∈ D
      simpa only [Equiv.apply_symm_apply] using x.property⟩
    have hx : (⟨e q.val, q.property⟩ : D) = x := Subtype.ext (e.apply_symm_apply x.val)
    change f.val q.val = pin x
    rw [f.property.2 q]
    exact congrArg pin hx⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    exact congrArg f.val (e.apply_symm_apply x)
  right_inv f := by
    apply Subtype.ext
    funext x
    exact congrArg f.val (e.symm_apply_apply x)

/-- The query expression for a finite source type with a chosen finite labeling. -/
noncomputable def reconstructFiniteWith [Finite X] [Fintype α]
    (oracle : PinnedOracle σ α) (S : Relations σ X) {D : Set X}
    (pin : D → α) (p a : ℕ) : ℕ := by
  letI : Fintype X := Fintype.ofFinite X
  let e := (Fintype.equivFin X).symm
  exact reconstructWith oracle (labelRelations S e) (labelPin e pin) p a

theorem reconstructFiniteWith_eq [Finite X] [Fintype α] (oracle : PinnedOracle σ α)
    (S : Relations σ X) (T : Relations σ α) {D : Set X} (pin : D → α)
    (p a : ℕ) (hp : p.Prime) (h : OracleCorrect T (p ^ a) oracle) :
    reconstructFiniteWith oracle S pin p a = Nat.card (PinnedHom S T pin) % p ^ a := by
  unfold reconstructFiniteWith
  rw [reconstructWith_eq_of_primePowerOracle oracle _ T _ p a hp h,
    Nat.card_congr (labelPinnedEquiv S T _ pin)]

/-- A finite source also admits reconstruction from an oracle correct modulo the prime. -/
theorem reconstructFiniteWith_eq_of_primeOracle [Finite X] [Fintype α]
    (oracle : PinnedOracle σ α) (S : Relations σ X) (T : Relations σ α)
    {D : Set X} (pin : D → α) (p a : ℕ) (hp : p.Prime) (h : OracleCorrect T p oracle) :
    reconstructFiniteWith oracle S pin p a = Nat.card (PinnedHom S T pin) % p ^ a := by
  unfold reconstructFiniteWith
  rw [reconstructWith_eq oracle _ T _ p a hp h, Nat.card_congr (labelPinnedEquiv S T _ pin)]

end HomRelDigits

#print axioms HomRelDigits.relPinnedEquiv
#print axioms HomRelDigits.queryAnswer_eq
#print axioms HomRelDigits.queryVertices_card_le
#print axioms HomRelDigits.guesses_card_le
#print axioms HomRelDigits.quotientSolutionsEquiv
#print axioms HomRelDigits.oracleDigit_eq
#print axioms HomRelDigits.reconstruct_eq
#print axioms HomRelDigits.reconstructWith_eq
#print axioms HomRelDigits.reconstructRelWith_eq
#print axioms HomRelDigits.reconstructWith_eq_of_primePowerOracle
#print axioms HomRelDigits.units_guess_card
#print axioms HomRelDigits.reconstructFiniteWith_eq
#print axioms HomRelDigits.reconstructFiniteWith_eq_of_primeOracle
