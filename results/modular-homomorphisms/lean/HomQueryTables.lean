import HomCost

open HomTransfer HomRelDigits HomDigits Relation

namespace HomQueryTables

universe u
variable {n : ℕ}

/-- A vertex label is an index in the input table. Representatives are materialized
in a vector after each merge. -/
abbrev LabelTable (n : ℕ) := Vector (Fin n) n
abbrev Edge (n : ℕ) := Fin n × Fin n

def mergeLabel (a b x : Fin n) : Fin n :=
  if x = a ∨ x = b then min a b else x

def merge (table : LabelTable n) (edge : Edge n) : LabelTable n :=
  let a := table.get edge.1
  let b := table.get edge.2
  Vector.ofFn fun x => mergeLabel a b (table.get x)

@[simp] theorem merge_get (table : LabelTable n) (edge : Edge n) (x : Fin n) :
    (merge table edge).get x = mergeLabel (table.get edge.1) (table.get edge.2) (table.get x) := by
  simp [merge, Vector.get]

def labelTable (edges : List (Edge n)) : LabelTable n :=
  edges.foldl merge (Vector.ofFn id)

def edgeRel (edges : List (Edge n)) (x y : Fin n) : Prop := (x, y) ∈ edges

private theorem eqvGen_const {X A : Type} {g : X → X → Prop} {f : X → A}
    (h : ∀ x y, g x y → f x = f y) {x y : X} (hxy : EqvGen g x y) : f x = f y := by
  induction hxy with
  | rel x y hr => exact h x y hr
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem merge_sound {g : Fin n → Fin n → Prop}
    (table : LabelTable n) (edge : Edge n) (he : g edge.1 edge.2)
    (h : ∀ x, EqvGen g x (table.get x)) (x : Fin n) :
    EqvGen g x ((merge table edge).get x) := by
  rw [merge_get]
  have hab : EqvGen g (table.get edge.1) (table.get edge.2) :=
    EqvGen.trans _ _ _ (EqvGen.symm _ _ (h edge.1)) (EqvGen.trans _ _ _ (EqvGen.rel _ _ he) (h edge.2))
  unfold mergeLabel
  split
  next hx =>
    apply EqvGen.trans _ _ _ (h x)
    rcases hx with ha | hb
    · rw [ha]
      by_cases hle : table.get edge.1 ≤ table.get edge.2
      · rw [min_eq_left hle]
        exact EqvGen.refl _
      · rw [min_eq_right (le_of_not_ge hle)]
        exact hab
    · rw [hb]
      by_cases hle : table.get edge.1 ≤ table.get edge.2
      · rw [min_eq_left hle]
        exact EqvGen.symm _ _ hab
      · rw [min_eq_right (le_of_not_ge hle)]
        exact EqvGen.refl _
  next => exact h x

private theorem fold_sound {g : Fin n → Fin n → Prop}
    (edges : List (Edge n)) (table : LabelTable n)
    (he : ∀ e ∈ edges, g e.1 e.2) (h : ∀ x, EqvGen g x (table.get x)) :
    ∀ x, EqvGen g x ((edges.foldl merge table).get x) := by
  induction edges generalizing table with
  | nil => exact h
  | cons e edges ih =>
    exact ih (merge table e) (fun e' he' => he e' (List.mem_cons_of_mem _ he'))
      (merge_sound table e (he e List.mem_cons_self) h)

private theorem fold_equal (edges : List (Edge n)) (table : LabelTable n) (x y : Fin n)
    (h : table.get x = table.get y) :
    (edges.foldl merge table).get x = (edges.foldl merge table).get y := by
  induction edges generalizing table with
  | nil => exact h
  | cons e edges ih =>
    apply ih (merge table e)
    simp only [merge_get, h]

private theorem fold_edge (edges : List (Edge n)) (table : LabelTable n) (x y : Fin n)
    (he : (x, y) ∈ edges) :
    (edges.foldl merge table).get x = (edges.foldl merge table).get y := by
  induction edges generalizing table with
  | nil => simp at he
  | cons e edges ih =>
    rcases List.mem_cons.mp he with rfl | he
    · apply fold_equal edges (merge table (x,y))
      simp [mergeLabel]
    · exact ih (merge table e) he

private theorem merge_le (table : LabelTable n) (e : Edge n) (x : Fin n) :
    (merge table e).get x ≤ table.get x := by
  rw [merge_get]
  unfold mergeLabel
  split
  next h =>
    rcases h with h | h
    · exact h ▸ min_le_left _ _
    · exact h ▸ min_le_right _ _
  next => exact le_rfl

private theorem fold_le (edges : List (Edge n)) (table : LabelTable n) (x : Fin n) :
    (edges.foldl merge table).get x ≤ table.get x := by
  induction edges generalizing table with
  | nil => exact le_rfl
  | cons e edges ih => exact le_trans (ih (merge table e)) (merge_le table e x)

theorem labelTable_rep (edges : List (Edge n)) (x : Fin n) :
    EqvGen (edgeRel edges) x ((labelTable edges).get x) := by
  apply fold_sound edges (Vector.ofFn id)
  · rintro ⟨a, b⟩ h
    exact h
  · intro y
    simpa [Vector.get] using (EqvGen.refl y : EqvGen (edgeRel edges) y y)

theorem labelTable_eq_iff (edges : List (Edge n)) (x y : Fin n) :
    (labelTable edges).get x = (labelTable edges).get y ↔ EqvGen (edgeRel edges) x y := by
  constructor
  · intro h
    exact EqvGen.trans _ _ _ (labelTable_rep edges x) (h ▸ EqvGen.symm _ _ (labelTable_rep edges y))
  · exact eqvGen_const (fun a b => fold_edge edges (Vector.ofFn id) a b)

theorem labelTable_least (edges : List (Edge n)) (x y : Fin n)
    (h : EqvGen (edgeRel edges) x y) : (labelTable edges).get x ≤ y := by
  rw [(labelTable_eq_iff edges x y).mpr h]
  simpa [labelTable, Vector.get] using fold_le edges (Vector.ofFn id) y

/-- Keeping the fixed points lists the quotient vertices, including isolated vertices. -/
def representatives (edges : List (Edge n)) : List (Fin n) :=
  (List.ofFn id).filter fun x => (labelTable edges).get x == x

theorem mem_representatives (edges : List (Edge n)) (x : Fin n) :
    x ∈ representatives edges ↔ (labelTable edges).get x = x := by
  simp [representatives, List.mem_ofFn]

theorem representative_is_representative (edges : List (Edge n)) (x : Fin n) :
    (labelTable edges).get x ∈ representatives edges := by
  rw [mem_representatives]
  exact ((labelTable_eq_iff edges x _).mpr (labelTable_rep edges x)).symm


abbrev Representative (edges : List (Edge n)) := {x // x ∈ representatives edges}

def repMap (edges : List (Edge n)) (x : Fin n) : Representative edges :=
  ⟨(labelTable edges).get x, representative_is_representative edges x⟩

theorem repMap_surjective (edges : List (Edge n)) : Function.Surjective (repMap edges) := by
  intro y
  exact ⟨y.val, Subtype.ext ((mem_representatives edges y.val).mp y.property)⟩

theorem repMap_eq_iff (edges : List (Edge n)) (x y : Fin n) :
    repMap edges x = repMap edges y ↔ EqvGen (edgeRel edges) x y := by
  rw [Subtype.ext_iff]
  change (labelTable edges).get x = (labelTable edges).get y ↔ _
  exact labelTable_eq_iff edges x y

/-- Read the least-label table as a representation of any quotient whose concrete
projection has precisely the listed generators. -/
noncomputable def relabelQuotient {Q : Type} (edges : List (Edge n)) (q : Fin n → Q)
    (hs : Function.Surjective q)
    (hq : ∀ x y, q x = q y ↔ EqvGen (edgeRel edges) x y) : Q ≃ Representative edges :=
  Equiv.ofBijective (fun a => repMap edges (hs a).choose) ⟨by
    intro a b hab
    rw [← (hs a).choose_spec, ← (hs b).choose_spec]
    exact (hq _ _).mpr ((repMap_eq_iff edges _ _).mp hab), by
    intro a
    obtain ⟨x, rfl⟩ := repMap_surjective edges a
    refine ⟨q x, (repMap_eq_iff edges _ _).mpr ?_⟩
    exact (hq _ _).mp (hs (q x)).choose_spec⟩

@[simp] theorem relabelQuotient_apply {Q : Type} (edges : List (Edge n)) (q : Fin n → Q)
    (hs : Function.Surjective q)
    (hq : ∀ x y, q x = q y ↔ EqvGen (edgeRel edges) x y) (x : Fin n) :
    relabelQuotient edges q hs hq (q x) = repMap edges x :=
  (repMap_eq_iff edges _ _).mpr ((hq _ _).mp (hs (q x)).choose_spec)

/-- Enumerating all potential generator pairs avoids a hidden equivalence-closure oracle. -/
def generatorEdges (g : Fin n → Fin n → Prop) [DecidableRel g] : List (Edge n) :=
  ((List.ofFn id).product (List.ofFn id)).filter fun e => g e.1 e.2

theorem generatorEdges_iff (g : Fin n → Fin n → Prop) [DecidableRel g] (x y : Fin n) :
    edgeRel (generatorEdges g) x y ↔ g x y := by
  simp [edgeRel,generatorEdges,List.mem_ofFn]

theorem generatorEdges_length (g : Fin n → Fin n → Prop) [DecidableRel g] :
    (generatorEdges g).length ≤ n*n := by
  simpa [generatorEdges, List.product, List.length_flatMap] using List.length_filter_le
    (fun e : Edge n => decide (g e.1 e.2)) ((List.ofFn id).product (List.ofFn id))

theorem generatorEdges_relation (g : Fin n → Fin n → Prop) [DecidableRel g] :
    edgeRel (generatorEdges g) = g := by
  funext x y
  exact propext (generatorEdges_iff g x y)

/-- This proof-only equivalence identifies the executable least-label table with
Lean's abstract quotient by the generator relation. No inverse is used to build a query. -/
noncomputable def generatedQuotientEquiv (g : Fin n → Fin n → Prop) [DecidableRel g] :
    Quot g ≃ Representative (generatorEdges g) :=
  relabelQuotient (generatorEdges g) (Quot.mk g) Quot.mk_surjective
    (by intro x y; rw [generatorEdges_relation]; exact Quot.eq)

@[simp] theorem generatedQuotientEquiv_apply (g : Fin n → Fin n → Prop) [DecidableRel g]
    (x : Fin n) :
    generatedQuotientEquiv g (Quot.mk g x) = repMap (generatorEdges g) x :=
  relabelQuotient_apply _ _ _ _ x

section Tables

variable {σ : Signature.{u}} {m : ℕ} {A : Type}

/-- A fixed-arity row is stored as a vector of vertex labels. -/
abbrev Rows (σ : Signature.{u}) (n : ℕ) :=
  (r : σ.Symbol) → List (Vector (Fin n) (σ.arity r))

def tableRelations (rows : Rows σ n) : Relations σ (Fin n) :=
  fun r row => ∃ v ∈ rows r, v.get = row

/-- A bounded-scan duplicate remover. Retain the last occurrence of an equal row. -/
def unique [DecidableEq A] : List A → List A
  | [] => []
  | x :: xs => if x ∈ xs then unique xs else x :: unique xs

@[simp] theorem mem_unique [DecidableEq A] (xs : List A) (a : A) :
    a ∈ unique xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp only [unique, if_pos h, ih, List.mem_cons]
      exact ⟨Or.inr, fun ha => ha.elim (fun hax => hax ▸ h) id⟩
    · simp [unique, h, ih]

theorem unique_length [DecidableEq A] (xs : List A) : (unique xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simpa [unique, h] using ih.trans (Nat.le_succ xs.length)
    · simpa [unique, h] using Nat.succ_le_succ ih

def mapRows (f : Fin n → Fin m) (rows : Rows σ n) : Rows σ m :=
  fun r => unique ((rows r).map (Vector.map f))

theorem mapRows_length (f : Fin n → Fin m) (rows : Rows σ n) (r : σ.Symbol) :
    (mapRows f rows r).length ≤ (rows r).length := by
  simpa [mapRows] using unique_length ((rows r).map (Vector.map f))

theorem mapRows_correct (f : Fin n → Fin m) (rows : Rows σ n)
    (r : σ.Symbol) (row : Fin (σ.arity r) → Fin m) :
    tableRelations (mapRows f rows) r row ↔
      ∃ source, tableRelations rows r source ∧ f ∘ source = row := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ((mem_unique _ _).mp hv)
    exact ⟨w.get, ⟨w, hw, rfl⟩, by funext i; simp [Function.comp_def, Vector.get]⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v.map f, (mem_unique _ _).mpr (List.mem_map_of_mem hv), by
      funext i
      simp [Function.comp_def, Vector.get]⟩

abbrev Pins (n : ℕ) (A : Type) := List (Fin n × A)

def pinRel (pins : Pins n A) (x : Fin n) (a : A) : Prop := (x, a) ∈ pins

/-- An explicit double scan suffices because all pin lists have polynomial length. -/
def conflicts [DecidableEq A] (pins : Pins n A) : Bool :=
  pins.any (fun i => pins.any (fun j => i.1 == j.1 && i.2 != j.2))

theorem conflicts_correct [DecidableEq A] (pins : Pins n A) :
    conflicts pins = true ↔ ¬PinConsistent (pinRel pins) := by
  classical
  unfold conflicts PinConsistent pinRel
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨⟨x, a⟩, ha, ⟨y, b⟩, hb, hxy, hab⟩ h
    change x = y at hxy
    subst y
    exact hab (h x a b ha hb)
  · push_neg
    rintro ⟨x, a, b, ha, hb, hab⟩
    exact ⟨(x, a), ha, (x, b), hb, rfl, hab⟩

def mergePins [DecidableEq A] (f : Fin n → Fin m) (pins : Pins n A) : Option (Pins m A) :=
  let mapped := pins.map (fun p => (f p.1, p.2))
  if conflicts mapped then none else some (unique mapped)

theorem mergePins_none [DecidableEq A] (f : Fin n → Fin m) (pins : Pins n A) :
    mergePins f pins = none ↔
      ¬PinConsistent (pinRel (pins.map (fun p => (f p.1, p.2)))) := by
  simp [mergePins, conflicts_correct]

theorem mergePins_some [DecidableEq A] (f : Fin n → Fin m) (pins : Pins n A)
    (out : Pins m A) (h : mergePins f pins = some out) :
    PinConsistent (pinRel out) ∧
      ∀ x a, pinRel out x a ↔ ∃ y, pinRel pins y a ∧ f y = x := by
  classical
  simp only [mergePins] at h
  split at h
  next hc => cases h
  next hc =>
    injection h with hout
    subst out
    have consistent : PinConsistent (pinRel (pins.map (fun p => (f p.1, p.2)))) := by
      by_contra hn
      exact hc ((conflicts_correct _).mpr hn)
    constructor
    · intro x a b ha hb
      exact consistent x a b ((mem_unique _ _).mp ha) ((mem_unique _ _).mp hb)
    · intro x a
      simp only [pinRel, mem_unique, List.mem_map]
      constructor
      · rintro ⟨⟨y, b⟩, hb, h⟩
        cases h
        exact ⟨y, hb, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(y, a), hy, rfl⟩

/-- The actual output table keeps the least labels, rather than abstract quotient values. -/
def quotientRows (edges : List (Edge n)) (rows : Rows σ n) :
    (r : σ.Symbol) → List (Vector (Representative edges) (σ.arity r)) :=
  fun r => unique ((rows r).map (Vector.map (repMap edges)))

def quotientTableRelations (edges : List (Edge n)) (rows : Rows σ n) :
    Relations σ (Representative edges) :=
  fun r row => ∃ v ∈ quotientRows edges rows r, v.get = row

theorem quotientRows_length (edges : List (Edge n)) (rows : Rows σ n) (r : σ.Symbol) :
    (quotientRows edges rows r).length ≤ (rows r).length := by
  simpa [quotientRows] using unique_length ((rows r).map (Vector.map (repMap edges)))

theorem representatives_length (edges : List (Edge n)) :
    (representatives edges).length ≤ n := by
  simpa [representatives] using List.length_filter_le
    (fun x : Fin n => (labelTable edges).get x == x) (List.ofFn id)

theorem quotientTableRelations_iff (edges : List (Edge n)) (rows : Rows σ n)
    (r : σ.Symbol) (row : Fin (σ.arity r) → Representative edges) :
    quotientTableRelations edges rows r row ↔
      ∃ source, tableRelations rows r source ∧ repMap edges ∘ source = row := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ((mem_unique _ _).mp hv)
    exact ⟨w.get, ⟨w, hw, rfl⟩, by funext i; simp [Function.comp_def, Vector.get]⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v.map (repMap edges), (mem_unique _ _).mpr (List.mem_map_of_mem hv), by
      funext i
      simp [Function.comp_def, Vector.get]⟩

/-- This is a semantic refinement, not merely an equal-cardinality assertion:
the concrete generated rows are exactly the transported quotient rows. -/
theorem quotientRows_refine {Q : Type} (edges : List (Edge n)) (rows : Rows σ n)
    (q : Fin n → Q) (hs : Function.Surjective q)
    (hq : ∀ x y, q x = q y ↔ EqvGen (edgeRel edges) x y)
    (r : σ.Symbol) (row : Fin (σ.arity r) → Q) :
    quotientTableRelations edges rows r (relabelQuotient edges q hs hq ∘ row) ↔
      ∃ source, tableRelations rows r source ∧ q ∘ source = row := by
  rw [quotientTableRelations_iff]
  constructor
  · rintro ⟨source, hsource, heq⟩
    refine ⟨source, hsource, ?_⟩
    funext i
    apply (relabelQuotient edges q hs hq).injective
    simpa only [Function.comp_apply, relabelQuotient_apply] using congrFun heq i
  · rintro ⟨source, hsource, rfl⟩
    refine ⟨source, hsource, ?_⟩
    funext i
    exact (relabelQuotient_apply edges q hs hq (source i)).symm

theorem generatedRows_refine (g : Fin n → Fin n → Prop) [DecidableRel g] (rows : Rows σ n)
    (r : σ.Symbol) (row : Fin (σ.arity r) → Quot g) :
    quotientTableRelations (generatorEdges g) rows r (generatedQuotientEquiv g ∘ row) ↔
      ∃ source, tableRelations rows r source ∧ Quot.mk g ∘ source = row :=
  quotientRows_refine (generatorEdges g) rows (Quot.mk g) Quot.mk_surjective
    (by intro x y; rw [generatorEdges_relation]; exact Quot.eq) r row

/-- Pins are materialized on the same least-label quotient, with conflicts rejected. -/
def quotientPins [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A) :
    Option (List (Representative edges × A)) :=
  let mapped := pins.map (fun p => (repMap edges p.1, p.2))
  if mapped.any (fun i => mapped.any (fun j => i.1 == j.1 && i.2 != j.2))
  then none else some (unique mapped)

def typedPinRel {X : Type} (pins : List (X × A)) (x : X) (a : A) : Prop := (x,a) ∈ pins

/-- A concrete replacement for the proof-only choice in selectPin. -/
def lookupPin {X : Type} [DecidableEq X] (x : X) : List (X × A) → Option A
  | [] => none
  | (y,a)::rest => if x=y then some a else lookupPin x rest

theorem lookupPin_some {X : Type} [DecidableEq X] (x : X)
    (pins : List (X × A)) (a : A) (h : lookupPin x pins = some a) :
    typedPinRel pins x a := by
  induction pins with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨y,b⟩
    simp only [lookupPin] at h
    split at h
    next hxy =>
      subst y
      injection h with hba
      subst b
      exact List.mem_cons_self
    next => exact List.mem_cons_of_mem _ (ih h)

theorem lookupPin_exists {X : Type} [DecidableEq X] (x : X)
    (pins : List (X × A)) :
    (∃ a, lookupPin x pins = some a) ↔ ∃ a, typedPinRel pins x a := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,lookupPin_some x pins a ha⟩
  · induction pins with
    | nil => simp [typedPinRel]
    | cons p rest ih =>
      rcases p with ⟨y,b⟩
      rintro ⟨a,ha⟩
      by_cases hxy : x=y
      · exact ⟨b,by simp [lookupPin,hxy]⟩
      · have ha' : typedPinRel rest x a := by
          rcases List.mem_cons.mp ha with heq | heq
          · exact False.elim (hxy (congrArg Prod.fst heq))
          · exact heq
        obtain ⟨c,hc⟩ := ih ⟨a,ha'⟩
        exact ⟨c,by simpa [lookupPin,hxy] using hc⟩

theorem lookupPin_agrees {X : Type} [DecidableEq X]
    (pins : List (X × A)) (h : PinConsistent (typedPinRel pins))
    (x : X) (a b : A) (ha : lookupPin x pins = some a) (hb : typedPinRel pins x b) :
    a=b :=
  h x a b (lookupPin_some x pins a ha) hb

theorem quotientPins_none [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A) :
    quotientPins edges pins = none ↔
      ¬PinConsistent (typedPinRel (pins.map (fun p => (repMap edges p.1, p.2)))) := by
  classical
  let mapped := pins.map (fun p => (repMap edges p.1, p.2))
  have hc : mapped.any (fun i => mapped.any (fun j => i.1 == j.1 && i.2 != j.2)) = true ↔
      ¬PinConsistent (typedPinRel mapped) := by
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    unfold PinConsistent typedPinRel
    constructor
    · rintro ⟨⟨x,a⟩, ha, ⟨y,b⟩, hb, hxy, hab⟩ h
      change x = y at hxy
      subst y
      exact hab (h x a b ha hb)
    · push_neg
      rintro ⟨x,a,b,ha,hb,hab⟩
      exact ⟨(x,a), ha, (x,b), hb, rfl, hab⟩
  unfold quotientPins
  change (if mapped.any (fun i => mapped.any (fun j => i.1 == j.1 && i.2 != j.2))
    then none else some (unique mapped)) = none ↔ _
  by_cases h : mapped.any (fun i => mapped.any (fun j => i.1 == j.1 && i.2 != j.2)) = true
  · simp only [if_pos h, true_iff]
    exact hc.mp h
  · have hcons : PinConsistent (typedPinRel mapped) := by
      by_contra hn
      exact h (hc.mpr hn)
    simp only [if_neg h, reduceCtorEq, false_iff]
    exact not_not.mpr hcons

theorem quotientPins_some [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A)
    (out : List (Representative edges × A)) (h : quotientPins edges pins = some out) :
    PinConsistent (typedPinRel out) ∧ out.length ≤ pins.length ∧
      ∀ x a, typedPinRel out x a ↔ ∃ y, pinRel pins y a ∧ repMap edges y = x := by
  classical
  simp only [quotientPins] at h
  split at h
  next hc => cases h
  next hc =>
    injection h with hout
    subst out
    have consistent : PinConsistent
        (typedPinRel (pins.map (fun p => (repMap edges p.1, p.2)))) := by
      by_contra hn
      have hm : quotientPins edges pins = none := (quotientPins_none edges pins).mpr hn
      simp only [quotientPins, if_neg hc] at hm
      cases hm
    refine ⟨?_, by simpa using unique_length (pins.map (fun p => (repMap edges p.1, p.2))), ?_⟩
    · intro x a b ha hb
      exact consistent x a b ((mem_unique _ _).mp ha) ((mem_unique _ _).mp hb)
    · intro x a
      simp only [typedPinRel, pinRel, mem_unique, List.mem_map]
      constructor
      · rintro ⟨⟨y,b⟩, hb, heq⟩
        cases heq
        exact ⟨y, hb, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(y,a), hy, rfl⟩

theorem quotientPins_refine [DecidableEq A] {Q : Type}
    (edges : List (Edge n)) (pins : Pins n A) (q : Fin n → Q)
    (hs : Function.Surjective q)
    (hq : ∀ x y, q x=q y ↔ EqvGen (edgeRel edges) x y)
    (out : List (Representative edges × A)) (hout : quotientPins edges pins=some out)
    (z : Q) (a : A) :
    typedPinRel out (relabelQuotient edges q hs hq z) a ↔
      ∃ x, pinRel pins x a ∧ q x=z := by
  rw [(quotientPins_some edges pins out hout).2.2]
  constructor
  · rintro ⟨x,hx,hrep⟩
    refine ⟨x,hx,?_⟩
    apply (relabelQuotient edges q hs hq).injective
    simpa only [relabelQuotient_apply] using hrep
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(relabelQuotient_apply edges q hs hq x).symm⟩

end Tables

end HomQueryTables

#print axioms HomQueryTables.labelTable_eq_iff

#print axioms HomQueryTables.generatedRows_refine

#print axioms HomQueryTables.lookupPin_agrees

#print axioms HomQueryTables.quotientPins_none

#print axioms HomQueryTables.quotientPins_refine
