import Mathlib.Data.Finite.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq

namespace HomTransfer

universe u v w z

/-- Relation symbols have fixed positive arities. Tuples are ordered and may repeat vertices. -/
structure Signature where
  Symbol : Type u
  arity : Symbol → ℕ
  positive : ∀ r, 0 < arity r

/-- A relational structure over the given vertex type. -/
abbrev Relations (σ : Signature) (A : Type v) := (r : σ.Symbol) → (Fin (σ.arity r) → A) → Prop

variable {σ : Signature} {A : Type v} {B : Type w} {X : Type z}

/-- A map preserves each named relation, with its argument order. -/
def Preserves (T : Relations σ A) (U : Relations σ B) (f : A → B) : Prop :=
  ∀ r t, T r t → U r (f ∘ t)

/-- A relational isomorphism has a bijective vertex map and reflects every relation. -/
abbrev Iso (T : Relations σ A) (U : Relations σ B) :=
  {e : A ≃ B // ∀ r t, U r (e ∘ t) ↔ T r t}

private theorem tupleMap_injective {f : A → B} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (fun t : Fin n → A => f ∘ t) := by
  intro s t h
  funext i
  exact hf (congrFun h i)

/-- The map induced on the tuples of a given relation. -/
def relationMap {T : Relations σ A} {U : Relations σ B} {f : A → B}
    (hf : Preserves T U f) (r : σ.Symbol) :
    {t // T r t} → {t // U r t} :=
  fun t => ⟨f ∘ t.1, hf r t.1 t.2⟩

theorem relationMap_injective {T : Relations σ A} {U : Relations σ B} {f : A → B}
    (hf : Preserves T U f) (hinj : Function.Injective f) (r : σ.Symbol) :
    Function.Injective (relationMap hf r) := by
  intro s t h
  exact Subtype.ext (tupleMap_injective hinj _ (congrArg Subtype.val h))

private theorem bijective_of_injective_of_card [Finite A] [Finite B] {f : A → B}
    (hinj : Function.Injective f) (hcard : Nat.card A = Nat.card B) :
    Function.Bijective f := by
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  exact (Fintype.bijective_iff_injective_and_card f).2
    ⟨hinj, by simpa only [Nat.card_eq_fintype_card] using hcard⟩

/-- An injective relation-preserving map between equal-sized structures is an isomorphism
if the two structures have the same number of tuples in each relation. -/
noncomputable def isoOfInjectiveOfCard [Finite A] [Finite B]
    {T : Relations σ A} {U : Relations σ B} {f : A → B}
    (hf : Preserves T U f) (hinj : Function.Injective f)
    (hcard : Nat.card A = Nat.card B)
    (hrels : ∀ r, Nat.card {t // T r t} = Nat.card {t // U r t}) : Iso T U := by
  refine ⟨Equiv.ofBijective f (bijective_of_injective_of_card hinj hcard), ?_⟩
  classical
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  intro r t
  change U r (f ∘ t) ↔ T r t
  refine ⟨?_, hf r t⟩
  intro ht
  obtain ⟨s, hs⟩ := (bijective_of_injective_of_card
    (relationMap_injective hf hinj r) (hrels r)).2 ⟨f ∘ t, ht⟩
  have hst : s.1 = t := tupleMap_injective hinj _ (congrArg Subtype.val hs)
  exact hst ▸ s.2

/-- For a finite structure, any injective endomorphism is an automorphism. -/
noncomputable def autoOfInjective [Finite A] {T : Relations σ A} {f : A → A}
    (hf : Preserves T T f) (hinj : Function.Injective f) : Iso T T :=
  isoOfInjectiveOfCard hf hinj rfl (fun _ => rfl)

theorem isIso_of_injective_endomorphism [Finite A] {T : Relations σ A} {f : A → A}
    (hf : Preserves T T f) (hinj : Function.Injective f) :
    ∃ e : Iso T T, (e.1 : A → A) = f :=
  ⟨autoOfInjective hf hinj, rfl⟩

instance [Finite B] [Finite A] {T : Relations σ A} {U : Relations σ B} :
    Finite (Iso T U) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  exact Finite.of_injective (fun e => (e.1 : A → B))
    (fun _ _ h => Subtype.ext (Equiv.coe_fn_injective h))

private theorem preserves_trans {C : Type*} {S : Relations σ X}
    {T : Relations σ A} {U : Relations σ C} {f : X → A} {g : A → C}
    (hf : Preserves S T f) (hg : Preserves T U g) : Preserves S U (g ∘ f) :=
  fun r t h => hg r (f ∘ t) (hf r t h)

private theorem iso_preserves {T : Relations σ A} {U : Relations σ B} (e : Iso T U) :
    Preserves T U e.1 :=
  fun r t h => (e.2 r t).2 h

private theorem iso_symm_preserves {T : Relations σ A} {U : Relations σ B} (e : Iso T U) :
    Preserves U T e.1.symm := by
  intro r t ht
  apply (e.2 r (e.1.symm ∘ t)).1
  simpa [Function.comp_def] using ht

/-- A partial pin is a prescribed target value on a subset of source vertices. -/
abbrev PinnedHom (S : Relations σ X) (T : Relations σ A) {P : Set X} (pin : P → A) :=
  {f : X → A // Preserves S T f ∧ ∀ x : P, f x.1 = pin x}

/-- A glued source and anchor are represented by a pair agreeing on every glued vertex.
The anchor is required to have an injective vertex map. -/
abbrev AnchorPair (S : Relations σ X) (T : Relations σ A) (U : Relations σ B)
    {P : Set X} (pin : P → A) :=
  {p : (A → B) × (X → B) // Preserves T U p.1 ∧ Function.Injective p.1 ∧
    Preserves S U p.2 ∧ ∀ x : P, p.2 x.1 = p.1 (pin x)}

/-- The diagonal anchor-pair fibre is the product of automorphisms and pinned maps. -/
noncomputable def anchorPairEquiv [Finite A]
    (S : Relations σ X) (T : Relations σ A) {P : Set X} (pin : P → A) :
    AnchorPair S T T pin ≃ Iso T T × PinnedHom S T pin where
  toFun a :=
    let e := autoOfInjective a.2.1 a.2.2.1
    (e, ⟨e.1.symm ∘ a.1.2, preserves_trans a.2.2.2.1 (iso_symm_preserves e), by
      intro x
      change e.1.symm (a.1.2 x.1) = pin x
      rw [a.2.2.2.2 x]
      exact e.1.symm_apply_apply (pin x)⟩)
  invFun a :=
    ⟨((a.1.1 : A → A), a.1.1 ∘ a.2.1),
      iso_preserves a.1, a.1.1.injective,
      preserves_trans (f := a.2.1) (g := a.1.1) a.2.2.1 (iso_preserves a.1), by
        intro x
        exact congrArg a.1.1 (a.2.2.2 x)⟩
  left_inv a := by
    apply Subtype.ext
    let e := autoOfInjective a.2.1 a.2.2.1
    change ((e.1 : A → A), e.1 ∘ e.1.symm ∘ a.1.2) = a.1
    exact Prod.ext rfl (funext fun x => e.1.apply_symm_apply (a.1.2 x))
  right_inv a := by
    apply Prod.ext
    · exact Subtype.ext (Equiv.coe_fn_injective rfl)
    · apply Subtype.ext
      funext x
      have h : (autoOfInjective (iso_preserves a.1) a.1.1.injective).1 = a.1.1 :=
        Equiv.coe_fn_injective rfl
      change (autoOfInjective (iso_preserves a.1) a.1.1.injective).1.symm
        (a.1.1 (a.2.1 x)) = a.2.1 x
      rw [h, Equiv.symm_apply_apply]

theorem anchorPair_card [Finite A] [Finite X]
    (S : Relations σ X) (T : Relations σ A) {P : Set X} (pin : P → A) :
    Nat.card (AnchorPair S T T pin) = Nat.card (Iso T T) * Nat.card (PinnedHom S T pin) :=
  (Nat.card_congr (anchorPairEquiv S T pin)).trans (Nat.card_prod _ _)

/-- An anchor requiring more vertices than the host contributes zero maps. -/
theorem anchorPair_card_eq_zero_of_card_lt [Finite A] [Finite B]
    (S : Relations σ X) (T : Relations σ A) (U : Relations σ B) {P : Set X} (pin : P → A)
    (h : Nat.card B < Nat.card A) : Nat.card (AnchorPair S T U pin) = 0 := by
  apply Nat.card_eq_zero.2
  exact Or.inl ⟨fun a => (Nat.not_le_of_lt h) (Nat.card_le_card_of_injective a.1.1 a.2.2.1)⟩

/-- The second ordering key is the total number of ordered relation tuples. -/
noncomputable def totalTuples [Fintype σ.Symbol] (T : Relations σ A) : ℕ :=
  ∑ r, Nat.card {t // T r t}

theorem relationCard_le_of_injective [Finite B]
    {T : Relations σ A} {U : Relations σ B} {f : A → B}
    (hf : Preserves T U f) (hinj : Function.Injective f) (r : σ.Symbol) :
    Nat.card {t // T r t} ≤ Nat.card {t // U r t} := by
  classical
  letI : Fintype B := Fintype.ofFinite B
  exact Nat.card_le_card_of_injective (relationMap hf r) (relationMap_injective hf hinj r)

theorem totalTuples_le_of_injective [Fintype σ.Symbol] [Finite B]
    {T : Relations σ A} {U : Relations σ B} {f : A → B}
    (hf : Preserves T U f) (hinj : Function.Injective f) :
    totalTuples T ≤ totalTuples U :=
  Finset.sum_le_sum (fun r _ => relationCard_le_of_injective hf hinj r)

theorem isIso_of_injective_of_totalTuples [Fintype σ.Symbol] [Finite A] [Finite B]
    {T : Relations σ A} {U : Relations σ B} {f : A → B}
    (hf : Preserves T U f) (hinj : Function.Injective f)
    (hcard : Nat.card A = Nat.card B) (htotal : totalTuples T = totalTuples U) :
    ∃ e : Iso T U, (e.1 : A → B) = f := by
  classical
  have hrels (r : σ.Symbol) : Nat.card {t // T r t} = Nat.card {t // U r t} := by
    apply Nat.le_antisymm (relationCard_le_of_injective hf hinj r)
    by_contra! hlt
    have hsum : totalTuples T < totalTuples U :=
      Finset.sum_lt_sum (fun s _ => relationCard_le_of_injective hf hinj s)
        ⟨r, Finset.mem_univ r, hlt⟩
    exact (ne_of_lt hsum) htotal
  exact ⟨isoOfInjectiveOfCard hf hinj hcard hrels, rfl⟩

/-- With the anchor ordering by vertex count then aggregate relation size, earlier hosts and
nonisomorphic tied hosts contribute zero injective anchor pairs. -/
theorem anchorPair_card_eq_zero_of_earlier_host [Fintype σ.Symbol] [Finite A] [Finite B]
    (S : Relations σ X) (T : Relations σ A) (U : Relations σ B) {P : Set X} (pin : P → A)
    (h : Nat.card B < Nat.card A ∨
      (Nat.card B = Nat.card A ∧
        (totalTuples U < totalTuples T ∨
          (totalTuples U = totalTuples T ∧ IsEmpty (Iso T U))))) :
    Nat.card (AnchorPair S T U pin) = 0 := by
  rcases h with h | ⟨hcard, h | ⟨htotal, hiso⟩⟩
  · exact anchorPair_card_eq_zero_of_card_lt S T U pin h
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun a =>
      (Nat.not_le_of_lt h) (totalTuples_le_of_injective a.2.1 a.2.2.1)⟩)
  · apply Nat.card_eq_zero.2
    refine Or.inl ⟨fun a => ?_⟩
    obtain ⟨e, _⟩ := isIso_of_injective_of_totalTuples a.2.1 a.2.2.1 hcard.symm htotal.symm
    exact hiso.false e

/-- The maps in the vertex-surjective part of the homomorphism count. -/
abbrev SurjHom (S : Relations σ X) (T : Relations σ A) :=
  {f : X → A // Preserves S T f ∧ Function.Surjective f}

private def autoId (T : Relations σ A) : Iso T T :=
  ⟨Equiv.refl A, fun _ _ => Iff.rfl⟩

private def autoSymm {T : Relations σ A} (e : Iso T T) : Iso T T := by
  refine ⟨e.1.symm, fun r t => ⟨?_, iso_symm_preserves e r t⟩⟩
  intro h
  have h' := iso_preserves e r (e.1.symm ∘ t) h
  simpa [Function.comp_def] using h'

private def autoTrans {T : Relations σ A} (e d : Iso T T) : Iso T T :=
  ⟨e.1.trans d.1, fun r t => (d.2 r (e.1 ∘ t)).trans (e.2 r t)⟩

private def postcompose {S : Relations σ X} {T : Relations σ A}
    (e : Iso T T) (f : SurjHom S T) : SurjHom S T :=
  ⟨e.1 ∘ f.1, preserves_trans (f := f.1) (g := e.1) f.2.1 (iso_preserves e),
    e.1.surjective.comp f.2.2⟩

private theorem postcompose_injective {S : Relations σ X} {T : Relations σ A}
    (f : SurjHom S T) : Function.Injective (fun e : Iso T T => postcompose e f) := by
  intro e d h
  apply Subtype.ext
  apply Equiv.coe_fn_injective
  funext y
  obtain ⟨x, rfl⟩ := f.2.2 y
  exact congrFun (congrArg Subtype.val h) x

private def surjOrbit (S : Relations σ X) (T : Relations σ A) : Setoid (SurjHom S T) where
  r f g := ∃ e : Iso T T, postcompose e f = g
  iseqv := {
    refl := fun f => ⟨autoId T, Subtype.ext rfl⟩
    symm := by
      rintro f g ⟨e, rfl⟩
      exact ⟨autoSymm e, Subtype.ext (funext fun x => e.1.symm_apply_apply (f.1 x))⟩
    trans := by
      rintro f g h ⟨e, rfl⟩ ⟨d, rfl⟩
      exact ⟨autoTrans e d, Subtype.ext rfl⟩ }

private theorem class_postcompose {S : Relations σ X} {T : Relations σ A}
    (e : Iso T T) (f : SurjHom S T) :
    Quotient.mk (surjOrbit S T) (postcompose e f) = Quotient.mk (surjOrbit S T) f :=
  (Quotient.sound (s := surjOrbit S T) (show ∃ d : Iso T T, postcompose d f =
    postcompose e f from ⟨e, rfl⟩)).symm

/-- Each postcomposition orbit of vertex-surjective maps is in bijection with the
automorphisms, using a chosen representative of its class. -/
noncomputable def surjOrbitEquiv (S : Relations σ X) (T : Relations σ A) :
    Iso T T × Quotient (surjOrbit S T) ≃ SurjHom S T := by
  let forward (p : Iso T T × Quotient (surjOrbit S T)) := postcompose p.1 p.2.out
  have hclass (p : Iso T T × Quotient (surjOrbit S T)) :
      Quotient.mk (surjOrbit S T) (forward p) = p.2 :=
    (class_postcompose p.1 p.2.out).trans (Quotient.out_eq p.2)
  refine Equiv.ofBijective forward ⟨?_, ?_⟩
  · rintro ⟨e, q⟩ ⟨d, r⟩ heq
    have hqr : q = r := (hclass (e, q)).symm.trans
      ((congrArg (Quotient.mk (surjOrbit S T)) heq).trans (hclass (d, r)))
    subst r
    exact Prod.ext (postcompose_injective q.out heq) rfl
  · intro f
    let q := Quotient.mk (surjOrbit S T) f
    have h : (surjOrbit S T).r q.out f := Quotient.exact (Quotient.out_eq q)
    obtain ⟨e, he⟩ := h
    exact ⟨(e, q), he⟩

/-- Vertex-surjective homomorphisms occur in multiples of the automorphism count. -/
theorem auto_card_dvd_surjHom_card [Finite A] [Finite X]
    (S : Relations σ X) (T : Relations σ A) :
    Nat.card (Iso T T) ∣ Nat.card (SurjHom S T) := by
  rw [← Nat.card_congr (surjOrbitEquiv S T), Nat.card_prod]
  exact Nat.dvd_mul_right _ _

/-- An earlier host in the ordering used for the anchored count. -/
structure EarlierTarget [Fintype σ.Symbol] (T : Relations σ A) where
  Vertex : Type w
  finite : Finite Vertex
  relations : Relations σ Vertex
  coefficient : ℕ
  earlier : Nat.card Vertex < Nat.card A ∨
    (Nat.card Vertex = Nat.card A ∧
      (totalTuples relations < totalTuples T ∨
        (totalTuples relations = totalTuples T ∧ IsEmpty (Iso T relations))))

noncomputable def earlierCount [Fintype σ.Symbol]
    (S : Relations σ X) (T : Relations σ A) {P : Set X} (pin : P → A)
    (targets : List (EarlierTarget T)) : ℕ :=
  (targets.map fun host => host.coefficient * Nat.card (AnchorPair S T host.relations pin)).sum

theorem earlierCount_eq_zero [Fintype σ.Symbol] [Finite A]
    (S : Relations σ X) (T : Relations σ A) {P : Set X} (pin : P → A)
    (targets : List (EarlierTarget T)) : earlierCount S T pin targets = 0 := by
  induction targets with
  | nil => rfl
  | cons host hosts ih =>
      haveI := host.finite
      have hz := anchorPair_card_eq_zero_of_earlier_host S T host.relations pin host.earlier
      change host.coefficient * Nat.card (AnchorPair S T host.relations pin) +
        earlierCount S T pin hosts = 0
      rw [hz, Nat.mul_zero, ih, Nat.add_zero]

/-- The canonical residue after subtracting the already evaluated larger contributions. -/
def correctedResidue (q observed known : ℕ) : ℕ :=
  (observed % q + q - known % q) % q

theorem correctedResidue_modEq {q observed known n larger : ℕ} (hpos : 0 < q)
    (hknown : Nat.ModEq q known larger)
    (hobserved : Nat.ModEq q observed (n + larger)) :
    Nat.ModEq q (correctedResidue q observed known) n := by
  have hq : Nat.ModEq q q 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)
  have hsum : Nat.ModEq q (observed % q + q) observed := by
    simpa only [Nat.add_zero] using (Nat.mod_modEq observed q).add hq
  have hkn : known % q ≤ observed % q + q :=
    (Nat.le_of_lt (Nat.mod_lt known hpos)).trans (Nat.le_add_left q _)
  apply Nat.ModEq.add_right_cancel ((Nat.mod_modEq known q).trans hknown)
  have hadd := (Nat.mod_modEq (observed % q + q - known % q) q).add_right (known % q)
  rw [Nat.sub_add_cancel hkn] at hadd
  exact hadd.trans (hsum.trans hobserved)

/-- Remove the known prime power and divide by the resulting unit in the prime field. -/
theorem quotient_recover {p a v unit observed n : ℕ}
    (hp : p.Prime) (hv : v < a) (hu : ¬p ∣ unit)
    (h : Nat.ModEq (p ^ a) observed (p ^ v * (unit * n))) :
    p ^ v ∣ observed ∧
      (((observed / p ^ v : ℕ) : ZMod p) * (unit : ZMod p)⁻¹) = (n : ZMod p) := by
  have hd : p ^ v ∣ p ^ a := pow_dvd_pow p hv.le
  have hobs : p ^ v ∣ observed := (h.dvd_iff hd).2 (dvd_mul_right _ _)
  have hd' : p ^ v * p ∣ p ^ a := by
    rw [← pow_succ]
    exact pow_dvd_pow p hv
  have hsmall := h.of_dvd hd'
  have hdiv : Nat.ModEq p (observed / p ^ v) (unit * n) := by
    have he := congrArg (fun k : ℕ => k / p ^ v) (show observed % (p ^ v * p) =
      (p ^ v * (unit * n)) % (p ^ v * p) from hsmall)
    simpa only [Nat.mod_mul_right_div_self, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
      using he
  have hz := (ZMod.natCast_eq_natCast_iff _ _ p).2 hdiv
  have hu' : (unit : ZMod p) ≠ 0 := fun hn => hu ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).1 hn)
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨hobs, ?_⟩
  rw [hz, Nat.cast_mul, ← div_eq_mul_inv, mul_div_cancel_left₀ _ hu']

/-- The oracle supplies a residue of the triangular anchored sum. The previously evaluated
larger contribution is available modulo the same prime power. -/
structure Inputs [Fintype σ.Symbol] (S : Relations σ X) (T : Relations σ A)
    {P : Set X} (pin : P → A) where
  p : ℕ
  exponent : ℕ
  valuation : ℕ
  unit : ℕ
  coefficient : ℕ
  earlier : List (EarlierTarget (σ := σ) T)
  largerContribution : ℕ
  knownLarger : ℕ
  observed : ℕ
  prime : p.Prime
  belowExponent : valuation < exponent
  diagonalFactor : coefficient * Nat.card (Iso T T) = p ^ valuation * unit
  unitAtPrime : ¬p ∣ unit
  largerCongruence : Nat.ModEq (p ^ exponent) knownLarger largerContribution
  oracleCongruence : Nat.ModEq (p ^ exponent) observed
    (coefficient * Nat.card (AnchorPair S T T pin) + earlierCount S T pin earlier +
      largerContribution)

/-- The corrected residue divides exactly by the diagonal prime power, and the quotient
times the inverse diagonal unit gives the pinned homomorphism count in the prime field. -/
def Claim [Fintype σ.Symbol] {S : Relations σ X} {T : Relations σ A}
    {P : Set X} {pin : P → A} (i : Inputs S T pin) : Prop :=
  let r := correctedResidue (i.p ^ i.exponent) i.observed i.knownLarger
  i.p ^ i.valuation ∣ r ∧
    (((r / i.p ^ i.valuation : ℕ) : ZMod i.p) * (i.unit : ZMod i.p)⁻¹) =
      (Nat.card (PinnedHom S T pin) : ZMod i.p)

theorem main_of_inputs [Fintype σ.Symbol] [Finite A] [Finite X]
    {S : Relations σ X} {T : Relations σ A} {P : Set X} {pin : P → A}
    (i : Inputs S T pin) : Claim i := by
  have horacle := i.oracleCongruence
  rw [earlierCount_eq_zero S T pin i.earlier, Nat.add_zero, anchorPair_card S T pin,
    ← Nat.mul_assoc, i.diagonalFactor, Nat.mul_assoc] at horacle
  exact quotient_recover i.prime i.belowExponent i.unitAtPrime
    (correctedResidue_modEq (pow_pos i.prime.pos _) i.largerCongruence horacle)

end HomTransfer

#print axioms HomTransfer.isIso_of_injective_endomorphism
#print axioms HomTransfer.anchorPair_card
#print axioms HomTransfer.anchorPair_card_eq_zero_of_card_lt
#print axioms HomTransfer.isIso_of_injective_of_totalTuples
#print axioms HomTransfer.anchorPair_card_eq_zero_of_earlier_host
#print axioms HomTransfer.auto_card_dvd_surjHom_card
#print axioms HomTransfer.quotient_recover
#print axioms HomTransfer.main_of_inputs
