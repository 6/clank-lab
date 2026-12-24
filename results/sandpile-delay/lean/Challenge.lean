import Delay

/-!
Definitions of a finite sandpile model and its two transience classes, the
question and the conjecture they concern, and the statements proved. The
proofs translate these definitions to the six-site computation in
`Delay.lean`.
-/
namespace Challenge

/-- Finitely many sites, each listed once. There are `arcs i j` arcs from
site `i` to site `j` and `sink i` arcs from `i` to the sink. -/
structure Model where
  Site : Type
  [dec : DecidableEq Site]
  sites : List Site
  complete : ∀ i, i ∈ sites
  nodup : sites.Nodup
  arcs : Site → Site → Nat
  sink : Site → Nat

attribute [instance] Model.dec

namespace Model
variable (M : Model)

abbrev Pile := M.Site → Nat

inductive Walk : M.Site → M.Site → Prop
  | refl (i) : Walk i i
  | step {i j k} : 0 < M.arcs i j → Walk j k → Walk i k

def Undirected := ∀ i j, M.arcs i j = M.arcs j i
def Loopless := ∀ i, M.arcs i i = 0
def Connected := ∀ i j, M.Walk i j
def SinkAccess := ∀ i, ∃ j, M.Walk i j ∧ 0 < M.sink j

/-- Number of arcs from `i` to sites, and to sites and the sink. -/
def ordinary (i : M.Site) : Nat := (M.sites.map (M.arcs i)).sum
def deg (i : M.Site) : Nat := M.ordinary i + M.sink i

def Stable (x : M.Pile) := ∀ i, x i < M.deg i
def topple (x : M.Pile) (i : M.Site) : M.Pile :=
  fun j => x j - (if j = i then M.deg i else 0) + M.arcs i j
def single (i : M.Site) (n : Nat) : M.Pile := fun j => if j = i then n else 0
def plus (x y : M.Pile) : M.Pile := fun i => x i + y i

/-- `Legal x l y`: toppling the sites in the list `l`, in order, is legal
from `x` and gives `y`. -/
inductive Legal : M.Pile → List M.Site → M.Pile → Prop
  | nil (x) : Legal x [] x
  | cons {x y i l} : M.deg i ≤ x i → Legal (M.topple x i) l y → Legal x (i :: l) y

/-- Grains that `i` receives from other sites if each `j` topples `f j` times. -/
def received (f : M.Pile) (i : M.Site) : Nat := (M.sites.map fun j => M.arcs j i * f j).sum

/-- Legal topplings and additions of single grains. -/
inductive Reaches : M.Pile → M.Pile → Prop
  | done (x) : Reaches x x
  | step {x y i} : M.deg i ≤ x i → Reaches (M.topple x i) y → Reaches x y
  | grain {x y} (i) : Reaches (M.plus x (M.single i 1)) y → Reaches x y

def Stabilizes (x y : M.Pile) := (∃ l, M.Legal x l y) ∧ M.Stable y
def Recurrent (y : M.Pile) := M.Stable y ∧ ∀ x, M.Reaches x y
def Transient (x : M.Pile) := ∃ y, M.Stabilizes x y ∧ ¬ M.Recurrent y
def weight (x : M.Pile) : Nat := (M.sites.map x).sum

/-- `T` is the global transience class. -/
def IsTcl (T : Nat) :=
  (∃ x, M.Transient x ∧ M.weight x = T) ∧ ∀ x, M.Transient x → M.weight x ≤ T
/-- `L` is the local transience class. -/
def IsLtcl (L : Nat) :=
  (∃ i, M.Transient (M.single i L)) ∧ ∀ i n, M.Transient (M.single i n) → n ≤ L

/-- Vertices, the sink included, and undirected edges with multiplicity. -/
def vertices : Nat := M.sites.length + 1
def edges : Nat := (M.sites.map M.ordinary).sum / 2 + (M.sites.map M.sink).sum

/-- Deleting the listed sites in order, each has height at least its number
of arcs to the sites still present. -/
def Deletes (y : M.Pile) : List M.Site → Prop
  | [] => True
  | i :: rest => (rest.map (M.arcs i)).sum ≤ y i ∧ Deletes y rest

/-- `Adds A k y`: from the empty pile, `k` grains were added one at a time at
sites in `A`, stabilizing after each, never adding to a recurrent state. The
result is `y`. -/
inductive Adds (A : M.Site → Prop) : Nat → M.Pile → Prop
  | start : Adds A 0 (fun _ => 0)
  | grain {k x y i} : A i → Adds A k x → ¬ M.Recurrent x →
      M.Stabilizes (M.plus x (M.single i 1)) y → Adds A (k+1) y

/-- `k` grains can be added in this way with the result still transient. -/
def Lasts (A : M.Site → Prop) (k : Nat) := ∃ y, M.Adds A k y ∧ ¬ M.Recurrent y

end Model

/-- Šunić's question. -/
def Question : Prop := ∀ M : Model, M.Undirected → M.Connected → M.SinkAccess →
  ∀ T L, M.IsTcl T → M.IsLtcl L → T ≤ 2 * L

/-- The conjecture of Choure and Vishwanathan, for a given notion of size. -/
def Conjecture (size : Model → Nat) : Prop := ∀ M : Model, M.Undirected → M.Loopless →
  M.Connected → M.SinkAccess → ∀ T L, M.IsTcl T → M.IsLtcl L → T ≤ L + size M

open Delay (Site)
open Delay.Site

/-- The table of values `u v w x y z` at the sites `a b c p q r`. -/
def table {α : Type} (u v w x y z : α) (i : Site) : α :=
  Site.casesOn (motive := fun _ => α) i u v w x y z

/-- The two linked triangles. Rows and columns are in the order `a b c p q r`. -/
def links : Site → Site → Nat := table
  (table 0 2 2 2 0 1)
  (table 2 0 2 1 2 0)
  (table 2 2 0 0 1 2)
  (table 2 1 0 0 3 3)
  (table 0 2 1 3 0 3)
  (table 1 0 2 3 3 0)

abbrev X (s : Nat) : Model where
  Site := Site
  sites := [a, b, c, p, q, r]
  complete i := by cases i <;> decide
  nodup := by decide
  arcs := links
  sink := table 0 0 0 s s s

/-! ### Translation to `Delay.lean` -/

variable {s : Nat}

theorem linksEq : links = Delay.edge := by funext i j; cases i <;> cases j <;> rfl

theorem ordEq (i : Site) : (X s).ordinary i = Delay.wt (Delay.edge i) := by
  cases i <;> rfl

theorem degEq (i : Site) : (X s).deg i = Delay.deg s i := by
  cases i <;> rfl

theorem toppleEq (x : Delay.Pile) (i : Site) : (X s).topple x i = Delay.fire s x i := by
  have e : links i i = 0 := by cases i <;> rfl
  funext j
  show x j - (if j = i then (X s).deg i else 0) + links i j = _
  unfold Delay.fire
  by_cases h : j = i
  · subst h; simp [e, degEq]
  · simp [h, linksEq]

theorem weightEq (x : Delay.Pile) : (X s).weight x = Delay.wt x := by
  show x a + (x b + (x c + (x p + (x q + (x r + 0))))) = _
  unfold Delay.wt; omega

theorem stableIff (x : Delay.Pile) : (X s).Stable x ↔ Delay.stable s x :=
  forall_congr' fun i => by rw [degEq]

theorem legalPath {x y : (X s).Pile} {l} (h : (X s).Legal x l y) : Delay.Path s x y := by
  induction h with
  | nil => exact .done _
  | cons l _ ih => exact .step (degEq (s := s) _ ▸ l) (toppleEq (s := s) _ _ ▸ ih)

theorem pathLegal {x y : (X s).Pile} (h : Delay.Path s x y) : ∃ l, (X s).Legal x l y := by
  induction h with
  | done => exact ⟨[], .nil _⟩
  | @step u v i l _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨i :: k, .cons ((degEq (s := s) i).symm ▸ l) ((toppleEq (s := s) u i).symm ▸ hk)⟩

theorem topplesIff {x y : (X s).Pile} : (∃ l, (X s).Legal x l y) ↔ Delay.Path s x y :=
  ⟨fun ⟨_, h⟩ => legalPath h, pathLegal⟩

-- A larger pile can be supplied one grain at a time.
theorem grains (n : Nat) : ∀ (x y z : Delay.Pile), (∀ i, x i ≤ y i) →
    Delay.wt y ≤ Delay.wt x + n → (X s).Reaches y z → (X s).Reaches x z := by
  induction n with
  | zero =>
    intro x y z le w h
    have e : x = y := by
      funext i
      have := le a; have := le b; have := le c
      have := le p; have := le q; have := le r
      unfold Delay.wt at w
      cases i <;> omega
    exact e ▸ h
  | succ n ih =>
    intro x y z le w h
    by_cases more : ∃ i, x i < y i
    · obtain ⟨i, hi⟩ := more
      refine .grain i (ih _ y z (fun j => ?_) ?_ h)
      · show x j + (if j = i then 1 else 0) ≤ y j
        have := le j
        split
        · subst_vars; omega
        · omega
      · have : Delay.wt ((X s).plus x ((X s).single i 1)) = Delay.wt x + 1 := by
          cases i <;> simp [Delay.wt, Model.plus, Model.single] <;> omega
        rw [this]
        omega
    · have e : x = y := funext fun i =>
        Nat.le_antisymm (le i) (Nat.le_of_not_lt fun h => more ⟨i, h⟩)
      exact e ▸ h

theorem reachesIff {x y : (X s).Pile} : (X s).Reaches x y ↔ Delay.Reach s x y := by
  constructor
  · intro h
    induction h with
    | done => exact .done _
    | step l _ ih => exact .step (degEq (s := s) _ ▸ l) (toppleEq (s := s) _ _ ▸ ih)
    | grain i _ ih => exact .add (fun _ => Nat.le_add_right _ _) ih
  · intro h
    induction h with
    | done => exact .done _
    | @step u v i l _ ih =>
      exact .step (i := i) ((degEq (s := s) i).symm ▸ l) ((toppleEq (s := s) u i).symm ▸ ih)
    | @add u v w le _ ih => exact grains (Delay.wt v) u v w le (by omega) ih

theorem recurrentIff (y : Delay.Pile) : (X s).Recurrent y ↔ Delay.recurrent s y :=
  and_congr (stableIff y) (forall_congr' fun _ => reachesIff)

theorem transientIff (x : Delay.Pile) : (X s).Transient x ↔ Delay.transient s x :=
  exists_congr fun y => by
    unfold Model.Stabilizes
    rw [topplesIff, stableIff, recurrentIff, and_assoc]

theorem stabIff (x y : (X s).Pile) :
    (X s).Stabilizes x y ↔ Delay.Path s x y ∧ Delay.stable s y :=
  and_congr topplesIff (stableIff y)

/-! ### The model -/

theorem undirected (s : Nat) : (X s).Undirected := by
  intro i j; cases i <;> cases j <;> rfl

theorem loopless (s : Nat) : (X s).Loopless := by
  intro i; cases i <;> rfl

theorem connected (s : Nat) : (X s).Connected := by
  have two (i j k : Site) (h : 0 < links i j) (h' : 0 < links j k) : (X s).Walk i k :=
    .step (j := j) h (.step (j := k) h' (.refl _))
  intro i j
  cases i <;> cases j <;>
    first
    | exact .refl _
    | exact .step (by decide : 0 < links _ _) (.refl _)
    | exact two _ a _ (by decide) (by decide)
    | exact two _ b _ (by decide) (by decide)
    | exact two _ c _ (by decide) (by decide)

theorem sinkAccess (hs : 1 ≤ s) : (X s).SinkAccess :=
  fun i => ⟨p, connected s i p, show 0 < s by omega⟩

/-! ### Stabilization -/

theorem receivedEq (f : (X s).Pile) (i : Site) : (X s).received f i = Delay.incoming f i := by
  have e : ∀ j, links j i = Delay.edge i j := fun j => by cases i <;> cases j <;> rfl
  show links a i * f a + (links b i * f b + (links c i * f c + (links p i * f p +
    (links q i * f q + (links r i * f r + 0))))) = _
  simp only [e]
  simp only [Delay.incoming, Delay.wt]
  omega

theorem least {x y : (X s).Pile} {l} (h : (X s).Legal x l y) :
    ∀ g : (X s).Pile, (∀ i, x i + (X s).received g i < g i * (X s).deg i + (X s).deg i) →
      ∀ i, l.count i ≤ g i := by
  induction h with
  | nil => intro g _ i; exact Nat.zero_le _
  | @cons u v i l leg _ ih =>
    intro g hg j
    have leg' : Delay.legal s u i := by
      show Delay.deg s i ≤ u i
      exact degEq (s := s) i ▸ leg
    have pos : 0 < g i := by
      have hi := hg i
      apply Nat.pos_of_ne_zero
      intro e
      rw [e, Nat.zero_mul] at hi
      omega
    let k : Delay.Pile := fun t => g t - Delay.stack i 1 t
    have eq : g = k + Delay.stack i 1 := by
      funext t
      by_cases e : t = i <;> simp [k, Delay.stack, e] <;> omega
    have hk := ih k fun t => by
      have ht := hg t
      rw [receivedEq, degEq, eq, Delay.move leg', Delay.prodOne] at ht
      rw [receivedEq, degEq, toppleEq]
      omega
    have hj := hk j
    simp only [k, Delay.stack] at hj
    rw [List.count_cons]
    by_cases e : j = i
    · subst e; simp at hj ⊢; omega
    · simp [e, Ne.symm e] at hj ⊢; omega

/-- Least action, existence and uniqueness of the stabilization, and what
happens to both under additions. -/
theorem stabilization (s : Nat) (hs : 1 ≤ s) :
    (∀ (x y : (X s).Pile) (l : List Site), (X s).Legal x l y → ∀ g : (X s).Pile,
      (∀ i, x i + (X s).received g i < g i * (X s).deg i + (X s).deg i) →
        ∀ i, l.count i ≤ g i) ∧
    (∀ x : (X s).Pile, ∃ y, (X s).Stabilizes x y ∧ ∀ z, (X s).Stabilizes x z → z = y) ∧
    (∀ x y w z : (X s).Pile, (X s).Stabilizes x y → (X s).Stabilizes ((X s).plus y w) z →
      (X s).Stabilizes ((X s).plus x w) z) ∧
    (∀ x y w z : (X s).Pile, (X s).Stabilizes x y → (X s).Recurrent y →
      (X s).Stabilizes ((X s).plus x w) z → (X s).Recurrent z) := by
  refine ⟨fun x y l h => least h, fun x => ?_, fun x y w z h k => ?_, fun x y w z h rec k => ?_⟩
  · obtain ⟨y, h, t⟩ := Delay.normal hs x
    refine ⟨y, (stabIff x y).2 ⟨h, t⟩, fun z hz => ?_⟩
    obtain ⟨k, tz⟩ := (stabIff x z).1 hz
    cases h.cancel k tz with
    | done => rfl
    | step l _ => exact absurd l (Nat.not_le_of_lt (t _))
  · obtain ⟨h, _⟩ := (stabIff x y).1 h
    obtain ⟨k, t⟩ := (stabIff _ z).1 k
    exact (stabIff _ z).2 ⟨(h.lift w).join k, t⟩
  · obtain ⟨h, _⟩ := (stabIff x y).1 h
    obtain ⟨k, t⟩ := (stabIff _ z).1 k
    refine (recurrentIff z).2 (Classical.byContradiction fun no => ?_)
    exact Delay.excludes h ((recurrentIff y).1 rec) w ⟨z, k, t, no⟩

/-! ### Tests for recurrence -/

/-- The first test: heights below the ordinary degrees. -/
theorem low (y : (X s).Pile) (h : ∀ i, y i < (X s).ordinary i) : ¬ (X s).Recurrent y := by
  intro rec
  obtain ⟨i, _, le⟩ := Delay.necessary ((recurrentIff y).1 rec) (fun _ => true) ⟨a, rfl⟩
  have lt := h i
  rw [ordEq] at lt
  simp only [Delay.inside, ite_true] at le
  exact Nat.not_le_of_lt lt le

/-- The second test: adding the sink multiplicities returns to `y`. -/
theorem burn (hs : 1 ≤ s) (y : (X s).Pile)
    (h : (X s).Stabilizes ((X s).plus y (X s).sink) y) : (X s).Recurrent y :=
  have e : (X s).sink = Delay.loss s := by funext i; cases i <;> rfl
  (recurrentIff y).2 (Delay.burns hs ((stableIff y).1 h.2) (topplesIff.1 (e ▸ h.1)))

-- Topple the sites still listed in `rest`, each once.
theorem deletePath (y : (X s).Pile) : ∀ (rest : List Site) (P : (X s).Pile), rest.Nodup →
    (∀ k : Site, P k + (rest.map (links k)).sum = y k + if k ∈ rest then (X s).deg k else 0) →
    (X s).Deletes y rest → (X s).Legal P rest y := by
  intro rest
  induction rest with
  | nil =>
    intro P _ h _
    have e : P = y := funext fun k => by simpa using h k
    exact e ▸ .nil _
  | cons i rest ih =>
    intro P nd h ⟨le, del⟩
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    have loop : links i i = 0 := loopless s i
    have le : (rest.map (links i)).sum ≤ y i := le
    have hi := h i
    simp [loop] at hi
    have leg : (X s).deg i ≤ P i := by omega
    refine .cons (i := i) leg (ih _ nd (fun k => ?_) del)
    have hk := h k
    have sym : links k i = links i k := undirected s k i
    show P k - (if k = i then (X s).deg i else 0) + links i k + _ = _
    by_cases e : k = i
    · subst e
      simp [loop, ni]
      omega
    · simp [e, sym] at hk ⊢
      omega

/-- The third test: a deletion order. -/
theorem deletion (hs : 1 ≤ s) (y : (X s).Pile) (t : (X s).Stable y) (order : List Site)
    (nd : order.Nodup) (all : ∀ i, i ∈ order) (h : (X s).Deletes y order) :
    (X s).Recurrent y := by
  refine burn hs y ⟨⟨order, deletePath y order _ nd (fun k => ?_) h⟩, t⟩
  have perm : order.Perm (X s).sites :=
    (List.perm_ext_iff_of_nodup nd (X s).nodup).2 fun i => ⟨fun _ => (X s).complete i, fun _ => all i⟩
  have sum : (order.map (links k)).sum = (X s).ordinary k := (perm.map _).sum_nat
  rw [sum]
  simp only [all, ite_true, Model.plus, Model.deg]
  omega

/-- The three tests together. -/
theorem tests (s : Nat) (hs : 1 ≤ s) (y : (X s).Pile) (t : (X s).Stable y) :
    ((∀ i, y i < (X s).ordinary i) → ¬ (X s).Recurrent y) ∧
    ((X s).Stabilizes ((X s).plus y (X s).sink) y → (X s).Recurrent y) ∧
    (∀ order : List Site, order.Nodup → (∀ i, i ∈ order) → (X s).Deletes y order →
      (X s).Recurrent y) :=
  ⟨low y, burn hs y, deletion hs y t⟩

/-! ### Main results -/

/-- Both exact transience classes. -/
theorem classes (s : Nat) (hs : 1 ≤ s) :
    (X s).Undirected ∧ (X s).Loopless ∧ (X s).Connected ∧ (X s).SinkAccess ∧
      (X s).IsTcl (6*s+42) ∧ (X s).IsLtcl (2*s+26) := by
  obtain ⟨⟨⟨x, tx, wx⟩, upper⟩, ⟨i, ti⟩, lupper⟩ := Delay.exactClasses s hs
  exact ⟨undirected s, loopless s, connected s, sinkAccess hs,
    ⟨⟨x, (transientIff x).2 tx, (weightEq x).trans wx⟩,
      fun z hz => (weightEq (s := s) z).symm ▸ upper z ((transientIff z).1 hz)⟩,
    ⟨i, (transientIff _).2 ti⟩, fun j n h => lupper j n ((transientIff _).1 h)⟩

theorem tclEq (hs : 1 ≤ s) {T : Nat} (h : (X s).IsTcl T) : T = 6*s+42 := by
  obtain ⟨_, _, _, _, ⟨⟨x, tx, wx⟩, u⟩, _⟩ := classes s hs
  obtain ⟨⟨y, ty, wy⟩, v⟩ := h
  exact Nat.le_antisymm (wy ▸ u y ty) (wx ▸ v x tx)

theorem ltclEq (hs : 1 ≤ s) {L : Nat} (h : (X s).IsLtcl L) : L = 2*s+26 := by
  obtain ⟨_, _, _, _, _, ⟨i, ti⟩, u⟩ := classes s hs
  obtain ⟨⟨j, tj⟩, v⟩ := h
  exact Nat.le_antisymm (u j _ tj) (v i _ ti)

theorem ratio (ε : Rat) (pos : 0 < ε) : ∃ S : Nat, ∀ s : Nat, S ≤ s →
    3 - ε < ((6*s+42 : Nat) : Rat) / ((2*s+26 : Nat) : Rat) ∧
      ((6*s+42 : Nat) : Rat) / ((2*s+26 : Nat) : Rat) < 3 + ε := by
  obtain ⟨S, hS⟩ : ∃ S : Nat, 36 / ε < (S : Rat) :=
    ⟨(36 / ε).ceil.toNat + 1, by
      have := Rat.le_ceil (x := 36 / ε)
      have : (((36 / ε).ceil : Int) : Rat) ≤ (((36 / ε).ceil.toNat : Int) : Rat) :=
        Rat.intCast_le_intCast.2 (Int.self_le_toNat _)
      rw [Rat.intCast_natCast] at this
      rw [Rat.natCast_add]
      grind⟩
  refine ⟨S, fun s h => ?_⟩
  have big : (S : Rat) ≤ (s : Rat) := Rat.natCast_le_natCast.2 h
  have nn : (0 : Rat) ≤ (s : Rat) := Rat.natCast_nonneg
  have d : (0 : Rat) < ((2*s+26 : Nat) : Rat) := by grind
  have key : 36 < ε * (s : Rat) := by
    have := (Rat.div_lt_iff pos).1 (show 36 / ε < (s : Rat) by grind)
    grind
  have prod : 0 ≤ ε * (s : Rat) := by grind
  constructor
  · rw [Rat.lt_div_iff d]
    grind
  · rw [Rat.div_lt_iff d]
    grind

/-- `T ≤ C * L` for every undirected model. -/
def Bound (C : Rat) : Prop := ∀ M : Model, M.Undirected → M.Connected → M.SinkAccess →
  ∀ T L : Nat, M.IsTcl T → M.IsLtcl L → (T : Rat) ≤ C * (L : Rat)

theorem atLeastThree (C : Rat) (h : Bound C) : 3 ≤ C := by
  refine Rat.not_lt.1 fun lt => ?_
  obtain ⟨S, hS⟩ := ratio (3 - C) (by grind)
  obtain ⟨u, _, k, t, T, L⟩ := classes (S+1) (by omega)
  have low := (hS (S+1) (by omega)).1
  have up := h (X (S+1)) u k t _ _ T L
  have pos : (0 : Rat) < ((2*(S+1)+26 : Nat) : Rat) := Rat.natCast_pos.2 (by omega)
  have := (Rat.lt_div_iff pos).1 low
  grind

/-- The answer to Šunić's question is no, by every `X s` with `6 ≤ s`. A
constant that works for every undirected model is at least three. In this
family the ratio of the two classes stays below three and tends to three. -/
theorem question :
    ¬ Question ∧ (∀ C : Rat, Bound C → 3 ≤ C) ∧
    (∀ s, 1 ≤ s → ∀ T L, (X s).IsTcl T → (X s).IsLtcl L → (2*L < T ↔ 6 ≤ s) ∧ T < 3*L) ∧
    ∀ ε : Rat, 0 < ε → ∃ S : Nat, ∀ s, 1 ≤ s → S ≤ s → ∀ T L : Nat,
      (X s).IsTcl T → (X s).IsLtcl L →
        3 - ε < (T : Rat) / (L : Rat) ∧ (T : Rat) / (L : Rat) < 3 + ε := by
  refine ⟨fun h => ?_, atLeastThree, fun s hs T L hT hL => ?_, fun ε pos => ?_⟩
  · obtain ⟨u, _, k, t, T, L⟩ := classes 6 (by decide)
    exact absurd (h (X 6) u k t _ _ T L) (by decide)
  · rw [tclEq hs hT, ltclEq hs hL]
    omega
  · obtain ⟨S, h⟩ := ratio ε pos
    refine ⟨S, fun s hs le T L hT hL => ?_⟩
    rw [tclEq hs hT, ltclEq hs hL]
    exact h s le

theorem edgesEq (s : Nat) : (X s).edges = 24 + 3*s := by
  show 48 / 2 + (0 + (0 + (0 + (s + (s + (s + 0)))))) = _
  omega

/-- The gap between the two classes against the size of the graph. The
conjecture fails for size the number of edges, and for vertices plus edges.
The gap stays below 4/3 of the number of edges. -/
theorem additive :
    ¬ Conjecture Model.edges ∧ ¬ Conjecture (fun M => M.vertices + M.edges) ∧
    ∀ s, 1 ≤ s → ∀ T L, (X s).IsTcl T → (X s).IsLtcl L →
      (X s).vertices = 7 ∧ (X s).edges = 3*s + 24 ∧ T = L + (4*s + 16) ∧
      (L + (X s).edges < T ↔ 9 ≤ s) ∧
      (L + ((X s).vertices + (X s).edges) < T ↔ 16 ≤ s) ∧
      3 * (T - L) < 4 * (X s).edges := by
  refine ⟨fun h => ?_, fun h => ?_, fun s hs T L hT hL => ?_⟩
  · obtain ⟨u, o, k, t, T, L⟩ := classes 9 (by decide)
    exact absurd (h (X 9) u o k t _ _ T L) (by decide)
  · obtain ⟨u, o, k, t, T, L⟩ := classes 16 (by decide)
    exact absurd (h (X 16) u o k t _ _ T L) (by decide)
  · have v : (X s).vertices = 7 := rfl
    rw [tclEq hs hT, ltclEq hs hL, v, edgesEq]
    omega

/-! ### Adding one grain at a time -/

theorem addsSum {A : Site → Prop} {k : Nat} {y : (X s).Pile} (h : (X s).Adds A k y) (hs : 1 ≤ s) :
    ∃ x : (X s).Pile, (X s).weight x = k ∧ (∀ i, x i ≠ 0 → A i) ∧ (X s).Stabilizes x y := by
  induction h with
  | start =>
    refine ⟨fun _ => 0, rfl, fun i h => absurd rfl h, ⟨[], .nil _⟩, fun i => ?_⟩
    rw [degEq]
    show 0 < Delay.deg s i
    cases i <;> simp [Delay.deg, Delay.wt, Delay.edge, Delay.row, Delay.loss] <;> omega
  | @grain k u v i ai _ _ st ih =>
    obtain ⟨x, wx, sx, hx⟩ := ih
    refine ⟨(X s).plus x ((X s).single i 1), ?_, fun j hj => ?_,
      (stabilization s hs).2.2.1 _ _ _ _ hx st⟩
    · rw [← wx, weightEq, weightEq]
      cases i <;> simp [Delay.wt, Model.plus, Model.single] <;> omega
    · by_cases e : j = i
      · exact e ▸ ai
      · exact sx j (by simpa [Model.plus, Model.single, e] using hj)

theorem sumAdds (hs : 1 ≤ s) {A : Site → Prop} : ∀ (k : Nat) (x y : (X s).Pile),
    (X s).weight x = k → (∀ i, x i ≠ 0 → A i) → (X s).Stabilizes x y → ¬ (X s).Recurrent y →
      (X s).Adds A k y := by
  intro k
  induction k with
  | zero =>
    intro x y w _ st _
    rw [weightEq] at w
    have e : x = fun _ => 0 := by
      funext i
      unfold Delay.wt at w
      cases i <;> omega
    subst e
    obtain ⟨u, _, only⟩ := (stabilization s hs).2.1 (fun _ => 0)
    obtain ⟨v, vw, _, hv⟩ := addsSum (.start (A := A)) hs
    have z : v = fun _ => 0 := by
      rw [weightEq] at vw
      funext i
      unfold Delay.wt at vw
      cases i <;> omega
    subst z
    rw [only y st, ← only _ hv]
    exact .start
  | succ k ih =>
    intro x y w supp st no
    have some : ∃ i, x i ≠ 0 := Classical.byContradiction fun none => by
      have z : ∀ i, x i = 0 := fun i => Classical.byContradiction fun h => none ⟨i, h⟩
      rw [weightEq] at w
      simp [Delay.wt, z] at w
    obtain ⟨i, hi⟩ := some
    let v : (X s).Pile := fun j => x j - if j = i then 1 else 0
    have e : x = (X s).plus v ((X s).single i 1) := by
      funext j
      by_cases h : j = i
      · subst h; simp [v, Model.plus, Model.single]; omega
      · simp [v, Model.plus, Model.single, h]
    have wv : (X s).weight v = k := by
      rw [e, weightEq] at w
      rw [weightEq]
      cases i <;> simp [Delay.wt, Model.plus, Model.single] at w ⊢ <;> omega
    obtain ⟨u, hu, _⟩ := (stabilization s hs).2.1 v
    have nu : ¬ (X s).Recurrent u := fun rec =>
      no ((stabilization s hs).2.2.2 v u _ y hu rec (e ▸ st))
    obtain ⟨z, hz, _⟩ := (stabilization s hs).2.1 ((X s).plus u ((X s).single i 1))
    have same : z = y := by
      obtain ⟨_, _, only⟩ := (stabilization s hs).2.1 x
      rw [only y st, only z (e ▸ (stabilization s hs).2.2.1 v u _ z hu hz)]
    refine .grain (supp i hi) (ih v u wv (fun j hj => supp j fun h => hj ?_) hu nu) nu (same ▸ hz)
    simp [v, h]

theorem lastsIff (hs : 1 ≤ s) (A : Site → Prop) (k : Nat) : (X s).Lasts A k ↔
    ∃ x : (X s).Pile, (X s).weight x = k ∧ (∀ i, x i ≠ 0 → A i) ∧ (X s).Transient x := by
  constructor
  · rintro ⟨y, h, no⟩
    obtain ⟨x, w, sx, st⟩ := addsSum h hs
    exact ⟨x, w, sx, y, st, no⟩
  · rintro ⟨x, w, sx, y, st, no⟩
    exact ⟨y, sumAdds hs k x y w sx st no, no⟩

theorem lastsOne (hs : 1 ≤ s) (i : Site) (k : Nat) :
    (X s).Lasts (· = i) k ↔ (X s).Transient ((X s).single i k) := by
  rw [lastsIff hs]
  have ws : (X s).weight ((X s).single i k) = k := by
    rw [weightEq]
    cases i <;> simp [Delay.wt, Model.single]
  constructor
  · rintro ⟨x, w, sx, t⟩
    have e : x = (X s).single i k := by
      have z : ∀ j, j ≠ i → x j = 0 := fun j h => Classical.byContradiction fun n => h (sx j n)
      rw [weightEq] at w
      funext j
      by_cases h : j = i
      · subst h
        cases j <;> simp [Delay.wt, Model.single, z] at w ⊢ <;> omega
      · simp [Model.single, h, z j h]
    exact e ▸ t
  · intro t
    refine ⟨_, ws, fun j hj => Classical.byContradiction fun h => hj ?_, t⟩
    simp [Model.single, h]

/-- Both classes count the grains that can be added one at a time, stabilizing
after each, with the state still transient. -/
theorem process (s : Nat) (hs : 1 ≤ s) :
    (∀ T, (X s).IsTcl T ↔
      (X s).Lasts (fun _ => True) T ∧ ∀ k, (X s).Lasts (fun _ => True) k → k ≤ T) ∧
    (∀ L, (X s).IsLtcl L ↔
      (∃ i, (X s).Lasts (· = i) L) ∧ ∀ i k, (X s).Lasts (· = i) k → k ≤ L) := by
  refine ⟨fun T => ?_, fun L => ?_⟩
  · simp only [lastsIff hs, Model.IsTcl]
    constructor
    · rintro ⟨⟨x, t, w⟩, u⟩
      exact ⟨⟨x, w, fun _ _ => trivial, t⟩, fun k ⟨z, wz, _, tz⟩ => wz ▸ u z tz⟩
    · rintro ⟨⟨x, w, _, t⟩, u⟩
      exact ⟨⟨x, t, w⟩, fun z tz => u _ ⟨z, rfl, fun _ _ => trivial, tz⟩⟩
  · simp only [lastsOne hs, Model.IsLtcl]

/-! Small checks of the definitions, and the axioms used. -/

example : (X 6).weight ((X 6).single p 38) = 38 := rfl
example : (X 6).edges = 42 ∧ (X 6).vertices = 7 := ⟨rfl, rfl⟩
example : ¬ (X 6).Stable ((X 6).single a 7) := fun h => absurd (h a) (by decide)
example : (X 6).Deletes (Delay.row 4 2 0 9 6 6) [p, q, r, a, b, c] := by
  simp [Model.Deletes, X, links, table, Delay.row]
example : ¬ (X 6).Deletes (Delay.row 4 2 0 8 6 6) [p, q, r, a, b, c] := by
  simp [Model.Deletes, X, links, table, Delay.row]

/-- info: 'Challenge.classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classes
/-- info: 'Challenge.question' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms question
/-- info: 'Challenge.stabilization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stabilization
/-- info: 'Challenge.tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tests
/-- info: 'Challenge.additive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms additive
/-- info: 'Challenge.process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms process

end Challenge
