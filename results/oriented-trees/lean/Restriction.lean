import Geometry
import LiftBand

/-! Restrict a tree to a whole band component by retracting each
outside subtree onto its point of attachment. -/
namespace Triad.Tree
variable {A V : Type} {E : V → V → Prop} {q : V → A}
  {P : V → Prop} {x y z r : V}

theorem Flat.trans (a : Flat E q x y) (b : Flat E q y z) : Flat E q x z := by
  induction b with
  | self => exact a
  | step _ e h ih => exact .step ih e h

theorem Flat.symm (s : ∀ {x y}, E x y → E y x) (a : Flat E q x y) :
    Flat E q y x := by
  induction a with
  | self => exact .self
  | step _ e h ih => exact Flat.trans (.step .self (s e) h.symm) ih

inductive Link (E : V → V → Prop) (P : V → Prop) (x : V) : V → Prop
  | self : P x → Link E P x x
  | step {y z : V} : Link E P x y → E y z → P z → Link E P x z

theorem Link.left (a : Link E P x y) : P x := by
  induction a <;> assumption

theorem Link.right (a : Link E P x y) : P y := by
  cases a <;> assumption

theorem Link.trans (a : Link E P x y) (b : Link E P y z) : Link E P x z := by
  induction b with
  | self => exact a
  | step _ e h ih => exact .step ih e h

theorem Link.symm (s : ∀ {x y}, E x y → E y x) (a : Link E P x y) :
    Link E P y x := by
  induction a with
  | self p => exact .self p
  | step b e h ih => exact Link.trans (.step (.self h) (s e) b.right) ih

namespace Root
variable (T : Root E r)
def LastIn (P : V → Prop) (x : V) (a : Subtype P) :=
  T.Under a.val x ∧ ∀ y, P y → T.Under y x → T.Under y a.val

include T in
theorem restrictTree (start : P r) (paths : ∀ y, P y → Link E P r y) :
    ∃ p, Contract E (fun a b : Subtype P => E a.val b.val) p := by
  have convex {y} (hy : P y) : ∀ a, T.Under a y → P a := by
    have link := paths _ hy
    clear hy
    induction link with
    | self =>
      intro a h
      exact ((T.all a).same (by have := h.le; have := T.zero; omega)) ▸ start
    | @step b c p e pc ih =>
      intro a h
      rcases T.direction e with f|f
      · rcases h.prev f with rfl|u
        · exact pc
        exact ih _ u
      · exact ih _ (.step h f)
  have ex (x) : ∃ a, T.LastIn P x a := by
    induction T.all x with
    | self => exact ⟨⟨_,start⟩,.self,fun _ _ e => e⟩
    | @step y z _ e ih =>
      by_cases k : P z
      · exact ⟨⟨_,k⟩,.self,fun _ _ h => h⟩
      obtain ⟨a,h,g⟩ := ih
      exact ⟨a,.step h e,fun b hb f => g _ hb ((f.prev e).resolve_left (fun t => k (t ▸ hb)))⟩
  let p := fun x => (ex x).choose
  have last (x) : T.LastIn P x (p x) := (ex x).choose_spec
  have fix (x : Subtype P) : p x.val = x := by
    have a := (last x.val).1
    have b := (last x.val).2 _ x.property .self
    exact Subtype.ext (a.same (Nat.le_antisymm a.le b.le))
  have back {a b} (e : T.Child a b) (k : ¬ P b) : p a = p b := by
    have h := (last a).1
    have f := (last b).1
    have l := (last b).2 _ (p a).property (.step h e)
    have u := (last a).2 _ (p b).property ((f.prev e).resolve_left
      (fun eq => k (eq ▸ (p b).property)))
    exact Subtype.ext (l.same (Nat.le_antisymm l.le u.le))
  have flat (x) : Flat E p (p x).val x := by
    induction T.all x with
    | self => rw [show p r = ⟨r,start⟩ from fix ⟨r,start⟩]; exact .self
    | @step a b _ e ih =>
      by_cases k : P b
      · rw [show p b = ⟨b,k⟩ from fix ⟨b,k⟩]; exact .self
      rw [← back e k]
      exact .step ih e.1 (back e k)
  have kept {a b} (e : T.Child a b) (diff : p a ≠ p b) : E (p a).val (p b).val := by
    have hb : P b := Classical.byContradiction (fun k => diff (back e k))
    have ha := convex hb _ e.under
    rw [show p a = ⟨a,ha⟩ from fix ⟨a,ha⟩,show p b = ⟨b,hb⟩ from fix ⟨b,hb⟩]
    exact e.1
  refine ⟨p,fun a => ⟨_,fix a⟩,?_,?_⟩
  · intro a b eq
    have f := flat a
    rw [eq] at f
    exact (f.symm T.symm).trans (flat b)
  · intro a b
    constructor
    · intro e
      exact ⟨by intro eq; subst b; have := T.step e; omega,_,_,e,fix a,fix b⟩
    · rintro ⟨diff,u,v,e,rfl,rfl⟩
      exact (T.direction e).elim (fun k => kept k diff) (fun k => T.symm (kept k (Ne.symm diff)))

end Root
end Triad.Tree

namespace Triad.Graph
open Tree
variable {V : Type} {G : Graph V} {h : Int} {x y : V}

theorem Walk.inside (w : G.Walk h x y) {K : G.Band h} (hx : K.mem x)
    (i : Nat) (hi : i ≤ w.t.n) : K.mem (w.v i) := by
  apply (K.whole _ _ _).mp hx
  exact ⟨⟨⟨i,w.t.z,fun k e => w.t.bounds _ (Nat.le_trans e hi),
    fun k e => w.t.step _ (Nat.lt_of_lt_of_le e hi)⟩,w.v,w.start,rfl,
    fun k e => w.level _ (Nat.le_trans e hi),fun k e => w.adj _ (Nat.lt_of_lt_of_le e hi)⟩⟩

namespace Band
variable (K : G.Band h)
abbrev Node := Subtype K.mem
def E (x y : K.Node) := G.Adj x.val y.val

theorem range (a : K.Node) : 0 ≤ G.z a.val ∧ G.z a.val ≤ h := by
  obtain ⟨w⟩ := K.connected _ _ a.property a.property
  have e := w.t.bounds 0 (Nat.zero_le _)
  rwa [← w.level _ (Nat.zero_le _),w.start] at e

theorem tree (t : Rooted G.Adj) (l : Three G.Adj) : Rooted K.E ∧ Three K.E := by
  obtain ⟨r,hr,_⟩ := K.low
  obtain ⟨T⟩ := t r
  have path (y) (hy : K.mem y) : Link G.Adj K.mem r y := by
    obtain ⟨w⟩ := K.connected _ _ hr hy
    have go (i) (b : i ≤ w.t.n) : Link G.Adj K.mem r (w.v i) := by
      induction i with
      | zero => rw [w.start]; exact .self hr
      | succ i ih => exact .step (ih (by omega)) (w.adj i b) (w.inside hr _ b)
    simpa only [w.finish] using go _ (Nat.le_refl _)
  obtain ⟨_,c⟩ := T.restrictTree hr path
  exact ⟨c.rooted t,c.three t l⟩

#print axioms tree
end Band
end Triad.Graph
