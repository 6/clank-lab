import Std

/- Conditional reduction only. Run with Lean 4.34.0. -/
namespace Gieseking
inductive Letter | a | b | A | B
open Letter
abbrev Word := List Letter
-- Congruence on words defining the group, with capitals for inverses.
inductive Same : Word → Word → Prop where
  | refl (x) : Same x x
  | symm {x y} : Same x y → Same y x
  | trans {x y z} : Same x y → Same y z → Same x z
  | ctx (u v) {x y} : Same x y → Same (u ++ x ++ v) (u ++ y ++ v)
  | aA : Same [a,A] []
  | Aa : Same [A,a] []
  | bB : Same [b,B] []
  | Bb : Same [B,b] []
  | rel : Same [a,a,b,b] [b,a]

structure Model (n : Nat) where
  f : Letter → Fin n → Fin n
  lawful : ∀ u v, Same u v → ∀ i, u.foldr f i = v.foldr f i

-- All lists used to sample are exhaustive without multiplicities.
def Full {n} (L : List (Model n)) := L.Nodup ∧ ∀ x, x ∈ L
-- Sum of integer-weighted point masses, allowing collisions.
abbrev Vec (α : Type) := List (α × Int)
open Classical in
noncomputable def sq {α} (r : α → α → Prop) (v : Vec α) : Int :=
  (v.map fun x => (v.map fun y => if r x.1 y.1 then x.2*y.2 else 0).sum).sum

-- A list of monomials with coefficient +1, repeats allowed.
abbrev Poly := List Word
def act {α} (mul : Word → α → α) (p : Poly) (v : Vec α) : Vec α :=
  p.flatMap fun w => v.map fun x => (mul w x.1, x.2)

def Bounded (p : Poly) (d lo : Nat) : Prop :=
  ∀ v : Vec Word, (d : Int) * sq Same (act List.append p v) ≤
    (lo : Int) * sq Same v

def Outlier {n} (p : Poly) (d hi : Nat) (x : Model n) : Prop :=
  ∃ v : Vec (Fin n), (v.map Prod.snd).sum = 0 ∧ 0 < sq Eq v ∧
    (hi : Int) * sq Eq v ≤
      (d : Int) * sq Eq (act (fun w i => w.foldr x.f i) p v)

open Classical in
noncomputable def num {α} (L : List α) (r : α → Prop) : Nat :=
  L.countP (fun x => decide (r x))

def FreeAt {n} (ws : List Word) (q : Nat) (x : Model n) : Prop :=
  ∀ w ∈ ws, q * num (List.finRange n) (fun i => w.foldr x.f i = i) < n

-- Fixed positive gap in squared norms with probability tending to one.
def Claim : Prop :=
  ∃ (p : Poly) (d lo hi : Nat), 0 < d ∧ lo < hi ∧ Bounded p d lo ∧
    ∀ m : Nat, ∃ N : Nat, ∀ n ≥ N, ∀ L : List (Model n), Full L →
      m * num L (fun x => ¬ Outlier p d hi x) ≤ L.length

structure Inputs : Prop where
  voltage : ∃ N : Nat, ∀ n ≥ N, ∀ L : List (Model n), Full L →
    n ^ (1098*n) ≤ L.length ^ 1000
  morseEncoding : ∃ (ws : List Word) (q N : Nat),
    (∀ w ∈ ws, ¬ Same w []) ∧ 0 < q ∧
    ∀ n ≥ N, ∀ L : List (Model n), Full L →
      (num L (FreeAt ws q)) ^ 1000 ≤ n ^ (1095*n)
  pingPong : ∀ (ws : List Word) (q : Nat), (∀ w ∈ ws, ¬ Same w []) → 0 < q →
    ∃ (p : Poly) (d lo hi N : Nat), 0 < d ∧ lo < hi ∧ Bounded p d lo ∧
      ∀ n ≥ N, ∀ x : Model n, ¬ FreeAt ws q x → Outlier p d hi x

private theorem mono {α} (L : List α) (r s : α → Prop) (h : ∀ x, r x → s x) :
    num L r ≤ num L s := by
  classical
  unfold num
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    by_cases hr : r x
    · simp [hr, h x hr, ih]
    · simp [hr]; omega

theorem main_of_inputs (h : Inputs) : Claim := by
  classical
  obtain ⟨k,hk⟩ := h.voltage
  obtain ⟨ws,q,j,hw,hq,hj⟩ := h.morseEncoding
  obtain ⟨p,d,lo,hi,t,hd,gap,b,hp⟩ := h.pingPong ws q hw hq
  refine ⟨p,d,lo,hi,hd,gap,b,?_⟩
  intro m
  refine ⟨max (max k j) (max t (m^1000 + 1)), ?_⟩
  intro n hn L hl
  have step : num L (fun x => ¬ Outlier p d hi x) ≤ num L (FreeAt ws q) :=
    mono _ _ _ fun x hx => by
      apply Classical.byContradiction
      intro bad
      exact hx (hp n (by omega) x bad)
  apply Nat.le_trans (Nat.mul_le_mul_left m step)
  have upper := hj n (by omega) L hl
  have lower := hk n (by omega) L hl
  have power : (m * num L (FreeAt ws q))^1000 ≤ L.length^1000 := by
    rw [Nat.mul_pow]
    refine Nat.le_trans (Nat.mul_le_mul (show m^1000 ≤ n by omega) upper) ?_
    rw [← Nat.pow_succ']
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) lower
  apply Classical.byContradiction
  intro bad
  exact Nat.not_lt_of_le power (Nat.pow_lt_pow_left (by omega) (by decide))

#print axioms main_of_inputs
end Gieseking
