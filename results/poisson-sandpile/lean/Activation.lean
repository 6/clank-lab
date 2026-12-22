import Height

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}
open Sandpile.Charges Sandpile.Packing

def firstDelay (P : Region d) (x : Site d) : Nat := if P x then 2 else 0
def badCount (P : Region d) (x : Site d) :=
  ((adj x).filter (fun y => decide (P y))).length

theorem first_formula (P : Region d) (A : Site d → Nat) (x : Site d) :
    Account.init A (firstDelay P) x = (A x:Int) + 2*d*firstDelay P x - 2*badCount P x := by
  have aux (l : List (Site d)) :
      total (fun y => (firstDelay P y : Int)) l =
        2*((l.filter (fun y => decide (P y))).length:Int) := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      by_cases h : P a <;> simp [firstDelay,h] at ih ⊢ <;> omega
  rw [Account.init,lap_eq,aux]
  unfold badCount; omega

structure Field (d : Nat) where
  P : Region d
  F : Nat → Region d

def Dominates (w : Field d) (A : Site d → Nat) (s r : Nat) :=
  (∀ x, ¬w.P x → d+2*s ≤ A x) ∧
  (∀ j, j < r → ∀ x, w.F j x → 4*d ≤ A x)

def flagged (g : Scales d) (w : Field d) (j : Nat) (x : Site d) :=
  ∀ y, g.addr j y = x → w.F j y

structure Ready (g : Scales d) (b : Account g) (w : Field d) (s r : Nat)
    (X : Nat → Region d) : Prop where
  irregular : ∀ x, s < 2*badCount w.P x → X 1 (g.addr 1 x)
  fix : ∀ j, 0 < j → ∀ x, X j (g.addr j x) → b.Gain x
  tests : ∀ j, j < r → ∀ x, ¬X (j+1) x →
    (g.stage j (j+1) (Nat.le_refl _)).Seeded x (flagged g w j) ((r-(j+1):Nat):Int)

namespace Ready
variable {g : Scales d} {b : Account g} {w : Field d} {s r : Nat}
  {A : Site d → Nat} {X : Nat → Region d}
  (ok : Ready g b w s r X) (dom : Dominates w A s r)
  (sum : s+r = d) (hr : 0 < r) (room : 9 ≤ s)

theorem safe (P : Region d) (A : Site d → Nat) (x : Site d) :
    -(4*(d:Int)) ≤ Account.init A (firstDelay P) x := by
  have m : badCount P x ≤ (adj x).length := List.length_filter_le _ _
  rw [degree] at m
  have n := Int.mul_nonneg (show 0 ≤ 2*(d:Int) by omega)
    (Int.natCast_nonneg (firstDelay P x))
  rw [first_formula]; omega

include ok dom sum hr room in
theorem activate : Nonempty (Inputs A) := by
  let h := firstDelay w.P
  let η := b.shifted A h
  have hd : 0 < d := by omega
  have reg (x : Site d) (no : ¬b.Gain x) : 2*badCount w.P x ≤ s :=
    Nat.le_of_not_gt (fun lt => no (ok.fix 1 (by omega) x (ok.irregular x lt)))
  have initial (x : Site d) : b.Gain x ∨ 2*(d:Int) ≤ Account.init A h x + r := by
    by_cases gain : b.Gain x
    · exact .inl gain
    right
    have := reg x gain
    unfold h; rw [first_formula]
    by_cases e : w.P x
    · rw [show firstDelay w.P x = 2 by simp [firstDelay,e]]
      omega
    · have := dom.1 x e
      rw [show firstDelay w.P x = 0 by simp [firstDelay,e]]
      omega
  have start (x : Site d) (e : b.Gain x ∨ ∃ j, j < r ∧ w.F j x) : seed g.G η x := by
    apply b.seed_at A h hd (safe _ _ _)
    by_cases gain : b.Gain x
    · exact .inl gain
    obtain ⟨j,hj,hf⟩ := e.resolve_left gain
    have := dom.2 j hj x hf
    have := reg x gain
    right
    have n := Int.mul_nonneg (show 0 ≤ 2*(d:Int) by omega) (Int.natCast_nonneg (h x))
    rw [first_formula]; unfold h at n; omega
  have tests : g.Tests η r := by
    intro j hj x
    by_cases mark : X (j+1) x
    · left; apply g.retain
      intro y hy _
      exact start y (.inl (ok.fix _ (by omega : 0 < j+1) y (by rwa [hy])))
    right
    intro Q eq z hz
    obtain ⟨u,hu,flag⟩ := ok.tests j hj x mark Q eq z hz
    exact ⟨u,hu,g.retain j u fun y hy _ => start y (.inr ⟨j,hj,flag y hy⟩)⟩
  exact ⟨g.L,g.n,g.E,g.H,b.sum h,r,g.assemble hr (by omega) tests
    fun j y avoid => b.retained_height A h hd r j y (safe _ _ _) (initial y) avoid⟩

#print axioms activate
end Ready
end
end Sandpile.Lattice
