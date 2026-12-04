import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Lean.Elab.Tactic.Omega

/-! The finite-set core of the one-call Exact Cover reduction.
A set of elements indexes the union of precisely their disjoint named voter blocks. -/

namespace TwoParty
open Finset

variable {E T W : Type*} [DecidableEq E] [DecidableEq T]

/-- Agreement for disjoint unions of the chosen labelled blocks. -/
def Consistent (win : Finset E → W → Prop) : Prop :=
  ∀ a b, Disjoint a b → (∃ v, win a v ∧ win b v) →
    ∀ w, win (a ∪ b) w ↔ win a w ∧ win b w

theorem pool {win : Finset E → W → Prop} (consistent : Consistent win)
    {u : Finset E} (hu : u.Nonempty) {v : W} (hv : ∀ e ∈ u, win {e} v) :
    ∀ w, win u w ↔ ∀ e ∈ u, win {e} w := by
  induction u using Finset.induction_on with
  | empty => simp at hu
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hsingle : win {a} v := hv a (by simp)
      have htail := ih hs (fun e he => hv e (mem_insert_of_mem he))
      have ht : win s v := (htail v).2 (fun e he => hv e (mem_insert_of_mem he))
      have hd : Disjoint ({a} : Finset E) s := by simpa using ha
      intro w
      simpa [htail w] using consistent {a} s hd ⟨v, hsingle, ht⟩ w
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp

/-- An exact cover in the input instance. Its size follows from the three-set assumption. -/
def Exact (u : Finset E) (edge : T → Finset E) (chosen : Finset T) : Prop :=
  ∀ e ∈ u, ∃! t, t ∈ chosen ∧ e ∈ edge t

omit [DecidableEq T] in
theorem size_of_exact {k : ℕ} {u : Finset E} {edge : T → Finset E} {s : Finset T}
    (hu : u.card = 3*k) (sub : ∀ t, edge t ⊆ u) (three : ∀ t, (edge t).card = 3)
    (cover : Exact u edge s) : s.card = k := by
  have hdis : s.toSet.PairwiseDisjoint edge := by
    intro t ht v hv htv
    apply Finset.disjoint_left.mpr
    intro e het hev
    obtain ⟨j, _, hj⟩ := cover e (sub t het)
    exact htv ((hj t ⟨ht, het⟩).trans (hj v ⟨hv, hev⟩).symm)
  have heq : s.biUnion edge = u := by
    ext e
    constructor
    · intro he
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp he
      exact sub t ht
    · intro he
      obtain ⟨t, ⟨ht, et⟩, _⟩ := cover e he
      exact Finset.mem_biUnion.mpr ⟨t, ht, et⟩
  have count := Finset.card_biUnion hdis
  rw [heq, hu] at count
  simp [three] at count
  omega

abbrev Candidate (T : Type*) (k : ℕ) := Option T × Fin k
abbrev Committee (T : Type*) [DecidableEq T] (k : ℕ) :=
  {w : Finset (Candidate T k) // w.card = k}

/-- Which real copies the single voter approves. A dummy never touches an element. -/
def Touch (edge : T → Finset E) {k : ℕ} (e : E) (c : Candidate T k) : Prop :=
  ∃ t, c.1 = some t ∧ e ∈ edge t

def One (edge : T → Finset E) {k : ℕ} (w : Committee T k) (e : E) : Prop :=
  ∃! c, c ∈ w.val ∧ Touch edge e c

omit [DecidableEq E] in
theorem lift_cover {k : ℕ} (hk : 0 < k) {u : Finset E} {edge : T → Finset E}
    {s : Finset T} (hsize : s.card = k) (hcover : Exact u edge s) :
    ∃ w : Committee T k, ∀ e ∈ u, One edge w e := by
  let copy : T → Candidate T k := fun t => (some t, ⟨0,hk⟩)
  have hinj : Function.Injective copy := by
    intro t v h
    exact Option.some.inj (congrArg Prod.fst h)
  let w : Committee T k := ⟨s.image copy, (card_image_of_injective s hinj).trans hsize⟩
  refine ⟨w, ?_⟩
  intro e he
  obtain ⟨t, ⟨ht, et⟩, huniq⟩ := hcover e he
  refine ⟨copy t, ⟨mem_image_of_mem copy ht, t, rfl, et⟩, ?_⟩
  rintro c ⟨hc, v, heq, ev⟩
  obtain ⟨t', ht', rfl⟩ := mem_image.mp hc
  have htv : t' = v := Option.some.inj heq
  have ht't : t' = t := huniq t' ⟨ht', htv ▸ ev⟩
  exact congrArg copy ht't

omit [DecidableEq E] in
theorem decode_cover [Fintype T] {k : ℕ} {u : Finset E} {edge : T → Finset E}
    {w : Committee T k} (h : ∀ e ∈ u, One edge w e) :
    ∃ s, Exact u edge s := by
  classical
  let s := Finset.univ.filter (fun t : T => ∃ j, (some t, j) ∈ w.val)
  refine ⟨s, ?_⟩
  intro e he
  obtain ⟨⟨ot, j⟩, ⟨hm, t, hot, het⟩, huniq⟩ := h e he
  change ot = some t at hot
  subst ot
  refine ⟨t, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hm⟩, het⟩, ?_⟩
  rintro t' ⟨ht', et'⟩
  obtain ⟨j', hj'⟩ := (Finset.mem_filter.mp ht').2
  have same := huniq (some t', j') ⟨hj', t', rfl, et'⟩
  exact Option.some.inj (congrArg Prod.fst same)

/-- Every returned winner answers the source decision, on yes and no instances.
The rule appears only through pooling disjoint electorates and its prescribed local winners. -/
theorem decide_from_any_winner [Fintype T] {k : ℕ} (hk : 0 < k) {u : Finset E}
    (hx : u.Nonempty) (hu : u.card = 3*k) (edge : T → Finset E)
    (sub : ∀ t, edge t ⊆ u) (three : ∀ t, (edge t).card = 3)
    (win : Finset E → Committee T k → Prop) (consistent : Consistent win)
    (party : ∀ e ∈ u, ∀ w, win {e} w ↔ One edge w e)
    (w : Committee T k) (hw : win u w) :
    (∃ s, Exact u edge s) ↔ ∀ e ∈ u, One edge w e := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨v, hv⟩ := lift_cover hk (size_of_exact hu sub three hs) hs
    have common : ∀ e ∈ u, win {e} v := fun e he => (party e he v).2 (hv e he)
    have localWins := (pool consistent hx common w).mp hw
    exact fun e he => (party e he w).1 (localWins e he)
  · exact decode_cover

/-- A distinct named voter for every element and position in its block. -/
def electorate {k : ℕ} (s : Finset E) : Finset (E × Fin k) := s ×ˢ Finset.univ

noncomputable def incident [Fintype T] {k : ℕ} (edge : T → Finset E) (e : E) :
    Finset (Candidate T k) := by
  classical
  exact Finset.univ.filter (Touch edge e)

omit [DecidableEq E] [DecidableEq T] in
@[simp] theorem mem_incident [Fintype T] {k : ℕ} (edge : T → Finset E) (e : E)
    (c : Candidate T k) : c ∈ incident edge e ↔ Touch edge e c := by
  classical
  simp [incident]

/-- The first voter approves the incident copies, every other voter their complement. -/
noncomputable def ballot [Fintype T] {k : ℕ} (edge : T → Finset E) (v : E × Fin k) :
    Finset (Candidate T k) :=
  if v.2.val = 0 then incident edge v.1 else Finset.univ \ incident edge v.1

/-- The singleton party axiom on arbitrary named electorates of exactly k voters. -/
def TwoPartyAgreement {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {k : ℕ} (rule : (V → Finset C) → Finset V → {w : Finset C // w.card = k} → Prop) : Prop :=
  ∀ b d i A, i ∈ d → d.card = k → k ≤ A.card → k ≤ (Finset.univ \ A).card →
    b i = A → (∀ j ∈ d, j ≠ i → b j = Finset.univ \ A) →
    ∀ w, rule b d w ↔ ∃! c, c ∈ w.val ∧ c ∈ A

omit [DecidableEq E] in
theorem enough_candidates [Fintype T] {k : ℕ} (edge : T → Finset E) (e : E)
    (covered : ∃ t, e ∈ edge t) :
    k ≤ (incident (k := k) edge e).card ∧ k ≤ (Finset.univ \ incident (k := k) edge e).card := by
  classical
  obtain ⟨t, ht⟩ := covered
  have bound (a : Option T) (p : Finset (Candidate T k)) (hp : ∀ j, (a, j) ∈ p) : k ≤ p.card := by
    let f : Fin k → Candidate T k := fun j => (a, j)
    have inj : Function.Injective f := fun i j h => congrArg Prod.snd h
    have sub : Finset.univ.image f ⊆ p := by
      intro c hc
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      exact hp j
    have h := Finset.card_le_card sub
    simpa [Finset.card_image_of_injective _ inj] using h
  constructor
  · exact bound (some t) _ (fun j => (mem_incident edge e _).2 ⟨t, rfl, ht⟩)
  · apply bound none
    intro j
    simp [Touch]

/-- Restricting a rule on these named voters to unions of blocks preserves consistency. -/
theorem consistent_blocks {k : ℕ} {win : Finset (E × Fin k) → W → Prop} (hc : Consistent win) :
    Consistent (fun s => win (electorate s)) := by
  intro a b hd hcommon w
  have hd' : Disjoint (electorate (k := k) a) (electorate b) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hd (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1
  have hu : electorate (k := k) (a ∪ b) = electorate a ∪ electorate b := by
    ext x
    simp [electorate]
  change win (electorate (a ∪ b)) w ↔ win (electorate a) w ∧ win (electorate b) w
  rw [hu]
  exact hc _ _ hd' hcommon w

/-- The exact decision equivalence for the actual ballots and named voters of the reduction. -/
theorem decide_on_ballots [Fintype T] {k : ℕ} (hk : 2 ≤ k) {u : Finset E}
    (hx : u.Nonempty) (hu : u.card = 3*k) (edge : T → Finset E)
    (sub : ∀ t, edge t ⊆ u) (three : ∀ t, (edge t).card = 3)
    (covered : ∀ e ∈ u, ∃ t, e ∈ edge t)
    (rule : (E × Fin k → Finset (Candidate T k)) → Finset (E × Fin k) → Committee T k → Prop)
    (consistent : ∀ b, Consistent (rule b)) (party : TwoPartyAgreement rule)
    (w : Committee T k) (hw : rule (ballot edge) (electorate u) w) :
    (∃ s, Exact u edge s) ↔ ∀ e ∈ u, One edge w e := by
  classical
  have pos : 0 < k := by omega
  apply decide_from_any_winner pos hx hu edge sub three _ (consistent_blocks (consistent (ballot edge))) _ w hw
  intro e he v
  let first : E × Fin k := (e, ⟨0, pos⟩)
  have ha := enough_candidates (k := k) edge e (covered e he)
  have hrest (j : E × Fin k) (hj : j ∈ electorate {e}) (hne : j ≠ first) :
      ballot edge j = Finset.univ \ incident edge e := by
    obtain ⟨x, l⟩ := j
    have heq : x = e := Finset.mem_singleton.mp (Finset.mem_product.mp hj).1
    subst x
    have hn : l.val ≠ 0 := by
      intro hz
      apply hne
      exact Prod.ext rfl (Fin.ext hz)
    simp [ballot, hn]
  have h := party (ballot edge) (electorate {e}) first (incident edge e)
    (by simp [electorate, first]) (by simp [electorate]) ha.1 ha.2 (by simp [first, ballot]) hrest v
  simpa [One] using h

/-- The two cross-party tests in Lackner–Skowron, Definition 2, after cross multiplication.
The party vote counts are 1 and k−1. A full receiving party or an empty sending party
satisfies its test immediately. Both same-party inequalities hold automatically. -/
def DHondtTwoParty (k capA capB a b : ℕ) : Prop :=
  (capA = a ∨ b = 0 ∨ b ≤ (k-1)*(a+1)) ∧ (capB = b ∨ a = 0 ∨ (k-1)*a ≤ b+1)

theorem dhondt_exact_seats {k capA capB a b : ℕ} (hk : 2 ≤ k)
    (ha : k ≤ capA) (hb : k ≤ capB) (hseats : a+b = k) :
    DHondtTwoParty k capA capB a b ↔ a = 1 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    by_cases hz : a = 0
    · subst a
      simp at h₁
      omega
    · by_contra h
      have htwo : 2 ≤ a := by omega
      have lower := Nat.mul_le_mul_left (k-1) htwo
      rcases h₂ with hcap | hempty | hineq <;> omega
  · intro h
    subst a
    constructor
    · right; right; omega
    · right; right; omega

#print axioms decide_on_ballots
#print axioms dhondt_exact_seats
end TwoParty
