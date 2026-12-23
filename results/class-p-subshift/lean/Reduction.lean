import Std

/- The substitution, the definitions and the last step of the proof, given two inputs
   that the other files prove. -/
namespace HKS

inductive X where | z | o | u | v | d deriving DecidableEq
inductive Y where | i | j | a | b deriving DecidableEq
open X Y

abbrev W := List X
abbrev Rule := X → W

def it {α : Type} (f : α → List α) : Nat → α → List α
  | 0, l => [l]
  | n+1, l => (f l).flatMap (it f n)

def prim (f : Rule) := ∃ n : Nat, 0 < n ∧ ∀ l t, t ∈ it f n l
def legal (f : Rule) (w : W) :=
  ∃ n l, ∃ r t : W, it f n l = r ++ w ++ t
def pal (w : W) := w.reverse = w
def mirror (f : Rule) :=
  ∃ p : W, pal p ∧ ∃ q : Rule, (∀ l, pal (q l)) ∧
    ((∀ l, f l = p ++ q l) ∨ (∀ l, f l = q l ++ p))
def unboundedPalindromes (f : Rule) :=
  ∀ n : Nat, ∃ w, legal f w ∧ pal w ∧ n ≤ w.length

def A : W := [u,v,v,u]
def B : W := [d,v,d]
def s : Rule
  | z => (List.replicate 5 A).flatten ++ [z,z,z] ++
          (List.replicate 5 A).flatten ++ [z,o,o,z]
  | o => (List.replicate 4 B).flatten ++ [o,o,o] ++
          (List.replicate 4 B).flatten ++ [z,o,o,z]
  | u => [z]
  | v => [o]
  | d => [o,z]

-- For primitive rules equality of these factor languages is equality of subshifts.
def Claim : Prop :=
  prim s ∧ unboundedPalindromes s ∧
    ¬ ∃ f : Rule, prim f ∧ mirror f ∧ ∀ w, legal f w ↔ legal s w

def e : Y → W | i => [z] | j => [o] | a => A | b => B
def h : Y → List Y
  | i => [j,i,a,a,a,a,a,i,i,i,a,a,a,a,a,i,j]
  | j => [j,i,b,b,b,b,j,j,j,b,b,b,b,i,j]
  | a => [j,i,i,j]
  | b => [j,i,j,i,j]
def block (n : Nat) (l : Y) := (it h n l).flatMap e
def P (n : Nat) := block n i
def Q (n : Nat) := block n j

def wt : W → Nat
  | [] => 0
  | x :: xs => (if x = d then 2 else 1) + wt xs

structure Inputs : Prop where
  forceCuts : ∀ f, prim f → mirror f → (∀ w, legal f w ↔ legal s w) →
    ∃ (n : Nat) (g : Rule), ∀ l, (e l).flatMap g = block (n+1) l
  -- A primitive word cannot be split into two commuting nonempty words.
  noSplit : ∀ n (r t : W), P n ++ Q n = r ++ t → r ++ t = t ++ r → r = [] ∨ t = []

theorem primitive : prim s := by
  refine ⟨3, by decide, ?_⟩
  intro l t
  cases l <;> cases t <;> decide

theorem connector (l : Y) : [o,z] ++ (e l).flatMap s = (h l).flatMap e ++ [o,z] := by
  cases l <;> decide

theorem basePal (l : Y) : (h l).reverse = h l ∧ pal (e l) := by
  cases l <;> unfold pal <;> decide

theorem iterSucc {α : Type} (f : α → List α) (n : Nat) (l : α) :
    it f (n+1) l = (it f n l).flatMap f := by
  induction n generalizing l with
  | zero => simp [it]
  | succ n ih =>
    change (f l).flatMap (it f (n+1)) = ((f l).flatMap (it f n)).flatMap f
    rw [List.flatMap_assoc, funext ih]

theorem glue (w : List Y) :
    [o,z] ++ ((w.flatMap e).flatMap s) = ((w.flatMap h).flatMap e) ++ [o,z] := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [List.flatMap_cons, List.flatMap_append]
    rw [← List.append_assoc, connector, List.append_assoc, ih, List.append_assoc]

theorem palMap {α β : Type} (f : α → List β) (hf : ∀ l, (f l).reverse = f l)
    (w : List α) : (w.flatMap f).reverse = w.reverse.flatMap f := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [hf, ih]

theorem palP (n : Nat) : pal (P n) := by
  have em : ∀ l, (e l).reverse = e l := fun l => (basePal l).2
  have hm : ∀ l, (h l).reverse = h l := fun l => (basePal l).1
  unfold pal P block
  rw [palMap e em]
  have hi : (it h n i).reverse = it h n i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterSucc, palMap h hm, ih]
  rw [hi]

theorem occurs (n : Nat) : ∃ r t : W, it s (n+1) d = r ++ [o] ++ P n ++ t := by
  induction n with
  | zero => exact ⟨[], [], rfl⟩
  | succ n ih =>
    obtain ⟨r, t, eq⟩ := ih
    let c := (List.replicate 4 B).flatten ++ [o,o,o] ++ (List.replicate 4 B).flatten ++ [z]
    have hs : s o = c ++ ([o] ++ [o,z]) := by rfl
    refine ⟨r.flatMap s ++ c, [o,z] ++ t.flatMap s, ?_⟩
    rw [iterSucc, eq, List.flatMap_append, List.flatMap_append, List.flatMap_append]
    have hg : [o,z] ++ (P n).flatMap s = P (n+1) ++ [o,z] := by
      unfold P block
      rw [iterSucc, glue]
    have ho : [o].flatMap s = s o := by rfl
    rw [ho, hs]
    simpa only [List.append_assoc] using
      congrArg (fun w => r.flatMap s ++ c ++ [o] ++ w ++ t.flatMap s) hg

theorem longPal : unboundedPalindromes s := by
  intro n
  have len : n < (P n).length := by
    induction n with
    | zero => decide
    | succ n ih =>
      simp [P, block, it, h] at ih ⊢
      omega
  obtain ⟨r, t, eq⟩ := occurs n
  exact ⟨P n, ⟨n+1, d, r ++ [o], t, eq⟩, palP n, Nat.le_of_lt len⟩

@[simp] theorem wtApp (r t : W) : wt (r ++ t) = wt r + wt t := by
  induction r with
  | nil => simp [wt]
  | cons l r ih => simp [wt, ih, Nat.add_assoc]

theorem balance (n : Nat) : wt (P n) = wt (Q n) ∧ 0 < wt (P n) ∧
    10 * wt (block n a) = 8 * wt (block n b) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [P, Q, block, it, h] at ih ⊢
    omega

theorem emptyOfZero (x : W) (h0 : wt x = 0) : x = [] := by
  cases x with
  | nil => rfl
  | cons l xs => simp [wt] at h0; split at h0 <;> omega

theorem splitWt {r t x y : W} (eq : r ++ t = x ++ y) (w : wt r = wt x) :
    r = x ∧ t = y := by
  rcases List.append_eq_append_iff.mp eq with ⟨l,rfl,rfl⟩ | ⟨l,rfl,rfl⟩ <;>
    rw [wtApp] at w <;> have hl := emptyOfZero l (by omega) <;> simp [hl]

theorem rotate {q p u' v' : W} (hq : q ≠ []) (hp : p ≠ [])
    (ns : ∀ r t : W, p ++ q = r ++ t → r ++ t = t ++ r → r = [] ∨ t = [])
    (h1 : u' ++ v' = q ++ p) (h2 : v' ++ u' = p ++ q) : v' = p := by
  rcases List.append_eq_append_iff.mp h1 with ⟨l,rfl,rfl⟩ | ⟨l,rfl,rfl⟩
  · have hc : l ++ (p ++ u') = (p ++ u') ++ l := by
      simpa [List.append_assoc] using h2
    have h0 := ns (p ++ u') l (by simp) hc.symm
    rcases h0 with bad | ok
    · simp [hp] at bad
    · simp [ok]
  · have hc : l ++ (v' ++ q) = (v' ++ q) ++ l := by
      simpa [List.append_assoc] using h2.symm
    have h0 := ns l (v' ++ q) (by simp) hc
    rcases h0 with ok | bad
    · simp [ok]
    · simp [hq] at bad

theorem main_of_inputs (I : Inputs) : Claim := by
  refine ⟨primitive, longPal, ?_⟩
  rintro ⟨f,hf,hp,hl⟩
  obtain ⟨n,g,he⟩ := I.forceCuts f hf hp hl
  have ha : (g u ++ g v) ++ (g v ++ g u) =
      (Q n ++ P n) ++ (P n ++ Q n) := by
    simpa [block, it, e, A, h, Q, P, List.append_assoc] using he a
  have hb : g d ++ (g v ++ g d) =
      (Q n ++ P n) ++ (Q n ++ (P n ++ Q n)) := by
    simpa [block, it, e, B, h, Q, P, List.append_assoc] using he b
  obtain ⟨hw,hwpos,_⟩ := balance n
  have neP : P n ≠ [] := by intro eq; simp [eq,wt] at hwpos
  have neQ : Q n ≠ [] := by intro eq; simp [eq,wt] at hw; omega
  have len := congrArg List.length ha
  simp only [List.length_append] at len
  obtain ⟨hh,ht⟩ := List.append_inj ha (by simp only [List.length_append]; omega)
  have vv := rotate neQ neP (I.noSplit n) hh ht
  rw [vv] at hb
  have hw' := congrArg wt hb
  simp only [wtApp] at hw'
  have mid := (splitWt hb (by simp only [wtApp]; omega)).2
  have same := (splitWt mid hw).1
  have bad := I.noSplit n (P n) (Q n) rfl (by rw [same])
  exact bad.elim neP neQ

end HKS
