import Std
/- A sign is encoded by its exponent of -1. Subsets are represented by
   a type S with membership, insertion and erasure. In a product the
   point set is the ordered sum and a subset is a pair of subsets. -/
namespace LV

structure Board (n : Nat) where
  E : Type
  S : Type
  lt : E → E → Bool
  has : S → E → Prop
  ins : S → E → S
  del : S → E → S
  size : S → Nat
  f : S → Bool

abbrev Weight := Nat → Nat → Bool
abbrev Bound := Nat → Bool → Prop

variable {n : Nat} (A : Board n)

structure Regular : Prop where
  bound : ∀ s, A.size s ≤ n
  inward : ∀ s x, A.has s x → A.size (A.del s x) + 1 = A.size s
  outward : ∀ s x, ¬ A.has s x → A.size (A.ins s x) = A.size s + 1
  twice : ∀ s x y, A.lt x y → ¬ A.has s x → ¬ A.has s y →
    A.size (A.ins (A.ins s x) y) = A.size s + 2
  trans : ∀ x y z, A.lt x y → A.lt y z → A.lt x z
  swap : ∀ s x y, A.has s x → ¬ A.has s y →
    A.size (A.ins (A.del s x) y) = A.size s
  inside : ∀ s, 0 < A.size s → ∃ x, A.has s x
  outside : ∀ s, A.size s < n → ∃ x, ¬ A.has s x

def GP (a b c : Bool) : Prop := a = b ∨ b = c

def pair (s : A.S) (x y : A.E) := A.f (A.ins (A.ins s x) y)
def one (s : A.S) (x : A.E) := A.f (A.ins s x)

def Grassmann : Prop :=
  ∀ s x y z t, A.lt x y → A.lt y z → A.lt z t →
  ¬ A.has s x → ¬ A.has s y → ¬ A.has s z → ¬ A.has s t →
  GP (pair A s x y ^^ pair A s z t)
     (pair A s x z ^^ pair A s y t)
     (pair A s x t ^^ pair A s y z)

def Adjacent : Prop :=
  ∀ s x y z, A.lt x y → A.lt y z →
  ¬ A.has s x → ¬ A.has s y → ¬ A.has s z →
  GP (pair A s x y ^^ one A s z)
     (pair A s x z ^^ one A s y)
     (pair A s y z ^^ one A s x)

structure Flag : Prop extends Regular A where
  gp : Grassmann A
  adj : Adjacent A

def raw (s : A.S) (x y : A.E) : Bool :=
  A.lt y x ^^ A.f (A.ins (A.del s x) y)

def D (s : A.S) (x y : A.E) : Bool :=
  raw A s x y ^^ A.f s ^^ A.f (A.del s x) ^^ A.f (A.ins s y)

def Flat (s : A.S) (d : Bool) : Prop :=
  ∀ x y, A.has s x → ¬ A.has s y → D A s x y = d

def Covers (p : Bound) : Prop :=
  ∀ s d, Flat A s d → p (A.size s) d

def Rows (s : A.S) : Prop :=
  ∀ x y z, A.has s x → ¬ A.has s y → ¬ A.has s z → D A s x y = D A s x z

def Factor (s : A.S) : Prop :=
  ∃ r c : A.E → Bool, ∀ x y, A.has s x → ¬ A.has s y → raw A s x y = (r x ^^ c y)

def join (w : Weight) : Board (n+n) where
  E := A.E ⊕ A.E
  S := A.S × A.S
  lt := fun x y => match x,y with
    | .inl a, .inl b | .inr a, .inr b => A.lt a b
    | .inl _, .inr _ => true
    | .inr _, .inl _ => false
  has := fun s x => match x with
    | .inl a => A.has s.1 a
    | .inr a => A.has s.2 a
  ins := fun s x => match x with
    | .inl a => (A.ins s.1 a, s.2)
    | .inr a => (s.1, A.ins s.2 a)
  del := fun s x => match x with
    | .inl a => (A.del s.1 a, s.2)
    | .inr a => (s.1, A.del s.2 a)
  size := fun s => A.size s.1 + A.size s.2
  f := fun s => w (A.size s.1) (A.size s.2) ^^ A.f s.1 ^^ A.f s.2

def pos : Weight := fun _ _ => false

def Claim (A : Board 12) (w v : Weight) : Prop :=
  let B := join (join (join A w) v) pos
  Grassmann B ∧ ∀ s, B.size s = 53 → ¬ Factor B s

abbrev seedBound : Bound := fun k _ => k ≠ 3
abbrev middle : Bound := fun k d => k ≠ 3 ∧ (4 ≤ k → k ≤ 15 → d = false)
abbrev upper : Bound := fun k d => (3 ≤ k → 16 ≤ k) ∧ (16 ≤ k → k ≤ 37 → d = false)

structure InputsV2 (A : Board 12) (w v : Weight) : Prop where
  flag : Flag A
  gap : Covers A seedBound
  products : ∀ {m} (B : Board m) (u : Weight), Flag B → Flag (join B u)
  first : Flag A → Covers A seedBound → Covers (join A w) middle
  second : ∀ B : Board 24, Flag B → Covers B middle → Covers (join B v) upper
  endpoint : ∀ B : Board 24, Flag B → Covers B middle →
    ∀ s, (join B v).size s = 5 → ¬ Rows (join B v) s
  obstruction : ∀ B : Board 48, Flag B → Covers B upper →
    (∀ s, B.size s = 5 → ¬ Rows B s) →
    ∀ s, (join B pos).size s = 53 → ¬ Factor (join B pos) s

theorem main_of_inputs {A : Board 12} {w v : Weight} (h : InputsV2 A w v) : Claim A w v := by
  have hF := h.products A w h.flag
  have hG := h.products _ v hF
  have hm := h.first h.flag h.gap
  exact ⟨(h.products _ pos hG).gp,
    h.obstruction _ hG (h.second _ hF hm) (h.endpoint _ hF hm)⟩

#print axioms main_of_inputs
end LV
