import Speed.Work
import Speed.Prune

namespace Forest

theorem lengthPut (b : Option Nat) (ds : Lists) : (put b ds).length ≤ ds.length := by
  cases b <;> simp [put]

theorem counts (k : Nat) (h : Host) :
    (choices k h).1.length ≤ 1 ∧ (choices k h).2.length ≤ degree h := by
  induction h using Host.rec (motive_2 := fun _ => True) with
  | nil | cons => trivial
  | leaf => simp [choices,degree]
  | more a bs ia _ =>
    have := lengthPut (choose k bs) (choices k a).2
    simp only [choices,List.length_append,degree]
    exact ⟨Nat.le_trans (lengthPut ..) ia.1, by omega⟩

theorem widths (k : Nat) (h : Host) :
    ∀ f ds, ds ∈ lists k h f → ds.length ≤ degree h := by
  induction h using Host.rec (motive_2 := fun _ => True) with
  | nil | cons => trivial
  | leaf =>
    intro f ds
    cases f <;> simp [lists,choices,degree]
  | more a bs ia _ =>
    intro f ds p
    rw [degree]
    rcases (listsMore ..).mp p with ⟨_,e⟩|⟨b,rs,_,v,rfl⟩
    · exact Nat.le.step (ia _ _ e)
    · exact Nat.succ_le_succ (ia _ _ v)

def rowWork (k : Nat) (h : Host) := ((choices k h).2.map (pWork k)).sum

theorem rowCost (k : Nat) (h : Host) :
    rowWork k h ≤ degree h * (unitCost k * (degree h + 1)) := by
  have bound (ds : Lists) (p : ∀ d ∈ ds, d.length ≤ degree h) :
      (ds.map (pWork k)).sum ≤ ds.length * (unitCost k * (degree h+1)) := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have a := ih (fun r m => p r (by simp [m]))
      have b : pWork k d ≤ unitCost k * (degree h+1) := by
        have := p d (by simp)
        exact Nat.le_trans (pCost k d) (Nat.mul_le_mul_left _ (by unfold slots; omega))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add a b
  exact Nat.le_trans (bound _ (widths k h true)) (Nat.mul_le_mul_right _ (counts k h).2)

-- Charge for each variable once with the width of its parent row.
mutual
def volume : Host → Nat
  | .leaf => 0
  | .more a bs => volume a + 1 + volumes bs
def volumes : Choices → Nat
  | .nil => 0
  | .cons h bs => volume h + volumes bs
end

mutual
def below (k : Nat) : Host → Nat
  | .leaf => 0
  | .more a bs => below k a + across k bs
def across (k : Nat) : Choices → Nat
  | .nil => 0
  | .cons h bs => below k h + rowWork k h + across k bs
end

theorem pricing (k n : Nat) (h : Host) (small : volume h ≤ n) :
    below k h + rowWork k h ≤ volume h * (unitCost k * (n+1)) := by
  let c := unitCost k * (n+1)
  have bound (a : Host) : volume a ≤ n →
      degree a ≤ volume a ∧ below k a + degree a * c ≤ volume a * c := by
    induction a using Host.rec (motive_2 := fun bs =>
        volumes bs ≤ n → across k bs ≤ volumes bs * c) with
    | leaf => simp [below,degree,volume]
    | nil => simp [across,volumes]
    | more a bs ia ib =>
      simp only [below,degree,volume]
      intro e
      have := ia (by omega)
      have := ib (by omega)
      simp only [Nat.add_mul,Nat.one_mul]
      omega
    | cons a bs ia ib =>
      rename_i e
      simp only [volumes,across,Nat.add_mul] at e ⊢
      obtain ⟨l,q⟩ := ia (by omega)
      have r : rowWork k a ≤ degree a * c :=
        Nat.le_trans (rowCost k a) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      exact Nat.add_le_add (by omega) (ib (by omega))
  obtain ⟨l,q⟩ := bound h small
  have r : rowWork k h ≤ degree h * c :=
    Nat.le_trans (rowCost k h) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  exact Nat.le_trans (Nat.add_le_add_left r _) q

end Forest
