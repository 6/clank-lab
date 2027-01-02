import Advice

/-! A tape is unrolled before any oracle values are supplied. -/
namespace BlackBox
open Separation Separation.Batch Finset
open scoped Classical
noncomputable section

variable {X α : Type} {q t m n : ℕ}

/-- A circuit evaluation with at most t Boolean queries. -/
inductive Bits (X α : Type) : ℕ → Type
  | out {t : ℕ} (a : α) : Bits X α t
  | ask {t : ℕ} (x : X) (next : Bool → Bits X α t) : Bits X α (t+1)

def Bits.run (o : X → Bool) : {t : ℕ} → Bits X α t → α
  | _, .out a => a
  | _, .ask x f => (f (o x)).run o

/-- The last constructor charges two pointer evaluations. No charge is
made for the number of possible answers, the width or local computation. -/
inductive Tree (X α : Type) : ℕ → Type
  | halt {q : ℕ} (a : Option α) : Tree X α q
  | ask {q : ℕ} (x : X) (next : Bool → Tree X α q) : Tree X α (q+1)
  | call {q t w : ℕ} (P S : Fin (w+1) → Bits X (Fin (w+1)) t)
      (next : Fin (w+1) → Tree X α q) : Tree X α (q+(t+t))

def ptr {w} (P S : Fin (w+1) → Bits X (Fin (w+1)) t) (o : X → Bool) :
    Table (Fin (w+1)) := fun v => ((P v).run o, (S v).run o)

def Valid {w} (a : Table (Fin (w+1))) :=
  (a 0).1 = 0 ∧ (a 0).2 ≠ 0 ∧ ∃! v, Sol 0 a v

def Tree.run (o : X → Bool) : {q : ℕ} → Tree X α q → Option α
  | _, .halt a => a
  | _, .ask x f => (f (o x)).run o
  | _, .call P S f =>
    if h : Valid (ptr P S o) then (f h.2.2.choose).run o else none

/-- Local certificates are measured on one varying block. -/
def Keep (z : Family m n) (q : ℕ) (p : Family m n → Prop) :=
  ∃ U : Fin m → Finset (V n), (∑ j, (U j).card ≤ q) ∧
    ∀ y, (∀ j, ∀ v ∈ U j, z j v = y j v) → p y

variable {z : Family m n} {p r s : Family m n → Prop}

lemma trivialKeep (h : ∀ y, p y) : Keep z q p :=
  ⟨fun _ => ∅, by simp, fun y _ => h y⟩

lemma Keep.join (hp : Keep z q p) (hr : Keep z t r)
    (h : ∀ y, p y → r y → s y) : Keep z (q+t) s := by
  obtain ⟨U,hu,a⟩ := hp
  obtain ⟨D,hd,b⟩ := hr
  refine ⟨fun j => U j ∪ D j, ?_,fun y e => h y
    (a y fun j v hv => e j v (mem_union_left _ hv))
    (b y fun j v hv => e j v (mem_union_right _ hv))⟩
  exact (sum_le_sum fun _ _ => card_union_le _ _).trans
    (by rw [sum_add_distrib]; exact Nat.add_le_add hu hd)

lemma keepRow (i : Fin m) (v : V n) (h : ∀ y, z i v = y i v → p y) :
    Keep z 1 p := by
  refine ⟨fun j => if j = i then {v} else ∅, ?_,fun y e => h y (e i v (by simp))⟩
  simp [apply_ite Finset.card]

def Local (o : Family m n → X → Bool) :=
  ∀ z x, Keep z 1 fun y => o z x = o y x

variable {o : Family m n → X → Bool}

lemma trace (ho : Local o) (z : Family m n) (a : Bits X α t) :
    Keep z t fun y => a.run (o z) = a.run (o y) := by
  induction a with
  | out => exact trivialKeep fun _ => rfl
  | ask x f ih =>
    refine (ih (o z x)).join (ho z x) fun y h e => ?_
    simp only [Bits.run, ← e, h]

/-- The label r can be arbitrary on a failing base. It is the same
for *every* agreeing run that returns, even on different inputs. -/
theorem replay (ho : Local o) (z : Family m n) (a : Tree X α q) :
    ∃ r : Option α, Keep z q fun y => ∀ v, a.run (o y) = some v → r = some v := by
  induction a with
  | halt a => exact ⟨a, trivialKeep fun _ _ h => h⟩
  | ask x f ih =>
    obtain ⟨r,hr⟩ := ih (o z x)
    refine ⟨r, hr.join (ho z x) fun y h e v hv => h v ?_⟩
    simpa only [Tree.run, ← e] using hv
  | @call q t w P S f ih =>
    let b := ptr P S (o z)
    by_cases ok : (b 0).1 = 0 ∧ (b 0).2 ≠ 0
    · obtain ⟨u,hu⟩ := solution_exists 0 b ok.1 ok.2
      obtain ⟨r,hr⟩ := ih u
      have ku : Keep z (t+t) fun y => Sol 0 (ptr P S (o y)) u := by
        refine (trace ho z (S u)).join (trace ho z (P (b u).2)) fun y hs hp => ?_
        left
        change (P ((S u).run (o y))).run (o y) ≠ u
        rw [← hs]
        exact fun he => hu (hp.trans he)
      refine ⟨r, hr.join ku fun y h hy v hv => ?_⟩
      rw [Tree.run] at hv
      split at hv
      · rename_i valid
        have eq := valid.2.2.choose_spec.2 u hy
        rw [← eq] at hv
        exact h v hv
      · contradiction
    · have k : Keep z (t+t) fun y => ¬ Valid (ptr P S (o y)) := by
        refine (trace ho z (P 0)).join (trace ho z (S 0)) fun y hp hs hv => ?_
        exact ok ⟨hp.trans hv.1,fun e => hv.2.1 (hs.symm.trans e)⟩
      refine ⟨none,(trivialKeep (z:=z) (q:=q) (p:=fun _ => True) fun _ => trivial).join k
        fun y _ hy v hv => ?_⟩
      simp only [Tree.run,hy,↓reduceDIte] at hv
      exact hv

def Wins (a : Tree X (V n) q) (o : X → Bool) (g : Table (V n)) :=
  ∃ v, a.run o = some v ∧ Sol none g v

lemma protect (ho : Local o) (z : Family m n) (i : Fin m) (a : Tree X (V n) q) :
    Keep z (q+1) fun y => Wins a (o y) (y i) → (∃ x, y i = graph x 1) →
      Sol none (z i) ((a.run (o y)).getD none) := by
  obtain ⟨r,h⟩ := replay ho z a
  refine h.join (keepRow i (r.getD none) (p:=fun y =>
    z i (r.getD none) = y i (r.getD none)) fun _ => id) ?_
  rintro y hy e ⟨v,hv,hs⟩ ⟨x,hx⟩
  rw [hy v hv] at e
  rw [hx] at hs e
  rw [hv]
  exact transfers hs e

def test (ho : Local o) (a : Fin m → Tree X (V n) q) : Test m n (m*(q+1)) where
  good i y := Wins (a i) (o y) (y i) ∧ ∃ x, y i = graph x 1
  label i y := ((a i).run (o y)).getD none
  mark z j := univ.biUnion fun i => (protect ho z i (a i)).choose j
  cost z := by
    simpa using union_le (fun i => (protect ho z i (a i)).choose)
      (fun i => (protect ho z i (a i)).choose_spec.1)
  force z y h i hy := (protect ho z i (a i)).choose_spec.2 y
    (fun j v hv => h j v (mem_biUnion.mpr ⟨_,mem_univ i,hv⟩)) hy.1 hy.2

#print axioms replay
#print axioms test
end
end BlackBox
