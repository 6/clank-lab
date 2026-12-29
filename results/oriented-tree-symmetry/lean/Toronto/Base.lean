import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

namespace Toronto

structure Tree (V : Type) where
  arc : V → V → Prop
  z : V → ℤ
  rise : ∀ {x y}, arc x y → z y = z x + 1
  tree : ∀ G : SimpleGraph V, (∀ x y, G.Adj x y ↔ arc x y ∨ arc y x) → G.IsTree
  f : V → V → V
  comm : ∀ x y, f x y = f y x
  idem : ∀ x, f x x = x
  poly : ∀ {a b c d}, arc a b → arc c d → arc (f a c) (f b d)

namespace Tree
variable {V : Type} (T : Tree V)

def Adj (x y : V) := T.arc x y ∨ T.arc y x
def Closed (A : Set V) := ∀ ⦃x y⦄, x ∈ A → y ∈ A → T.f x y ∈ A
def Strong (A : Set V) := T.Closed A ∧ ∀ S : Set V, S.Nonempty → S ⊆ A →
  (∀ ⦃x y⦄, x ∈ S → y ∈ A → T.f x y ∈ S) → A ⊆ S
def AtLevel (A : Set V) (i : ℤ) := ∀ ⦃x⦄, x ∈ A → T.z x = i
def InBand (l h : ℤ) (x : V) := l ≤ T.z x ∧ T.z x ≤ h
inductive Conn (l h : ℤ) (x : V) : V → Prop
  | refl : T.InBand l h x → Conn l h x x
  | step {y z} : Conn l h x y → T.Adj y z → T.InBand l h z → Conn l h x z

def SD (R : V → V → Prop) (A B : Set V) :=
  (∀ ⦃x⦄, x ∈ A → ∃ y ∈ B, R x y) ∧ (∀ ⦃y⦄, y ∈ B → ∃ x ∈ A, R x y)
def Good (A : Set V) := T.Strong A ∧ A.Nontrivial ∧ ∃ i, T.AtLevel A i

inductive Run : Set V → V → Set V → V → Prop
  | refl {A x} : T.Good A → x ∈ A → Run A x A x
  | step {A B C x y z} : Run A x B y → T.Good C → SD T.Adj B C → z ∈ C → T.Adj y z → Run A x C z

def Cross (l h : ℤ) (x y : V) := T.z x = l ∧ T.z y = h ∧
  (T.Adj x y ∨ ∃ u v, T.Adj x u ∧ T.Conn (l+1) (h-1) u v ∧ T.Adj v y)

def flip : Tree V where
  arc x y := T.arc y x
  z x := -T.z x
  rise := by intro x y e; have := T.rise e; omega
  tree := by intro G e; exact T.tree G fun x y => (e x y).trans or_comm
  f := T.f
  comm := T.comm
  idem := T.idem
  poly := by intro a b c d e g; exact T.poly e g

variable {T} {l h a b : ℤ} {x y z : V}

theorem Adj.symm (e : T.Adj x y) : T.Adj y x := Or.symm e

theorem Conn.left (p : T.Conn l h x y) : T.InBand l h x := by
  induction p with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

theorem Conn.right (p : T.Conn l h x y) : T.InBand l h y := by
  cases p with
  | refl hx => exact hx
  | step _ _ hy => exact hy

theorem Conn.trans (p : T.Conn l h x y) (q : T.Conn l h y z) : T.Conn l h x z := by
  induction q with
  | refl => exact p
  | step _ e hz ih => exact ih.step e hz

theorem Conn.symm (p : T.Conn l h x y) : T.Conn l h y x := by
  induction p with
  | refl hx => exact .refl hx
  | step p e hz ih => exact (Conn.step (.refl hz) e.symm p.right).trans ih

theorem Conn.mono (p : T.Conn l h x y) (ha : a ≤ l) (hb : h ≤ b) : T.Conn a b x y := by
  induction p with
  | refl hx => exact .refl ⟨ha.trans hx.1,hx.2.trans hb⟩
  | step _ e hz ih => exact ih.step e ⟨ha.trans hz.1,hz.2.trans hb⟩

theorem conn_flip (T : Tree V) {l h x y} : T.flip.Conn l h x y ↔ T.Conn (-h) (-l) x y := by
  have eq : ∀ x, T.flip.InBand l h x ↔ T.InBand (-h) (-l) x := by
    intro v; unfold InBand; change (l ≤ -T.z v ∧ -T.z v ≤ h) ↔ _; omega
  constructor
  · intro p; induction p with
    | refl hx => exact .refl ((eq _).mp hx)
    | step _ e hz ih => exact ih.step (Or.symm e) ((eq _).mp hz)
  · intro p; induction p with
    | refl hx => exact .refl ((eq _).mpr hx)
    | step _ e hz ih => exact ih.step (Or.symm e) ((eq _).mpr hz)

variable (T)
def Inside (l h : ℤ) (A : Set V) := ∀ ⦃x⦄, x ∈ A → T.InBand l h x

inductive Chain (l h : ℤ) : Set V → Set V → Prop
  | refl {A} : T.Good A → T.Inside l h A → Chain l h A A
  | step {A B C} : Chain l h A B → T.Good C → T.Inside l h C → SD T.Adj B C → Chain l h A C

end Tree
end Toronto
