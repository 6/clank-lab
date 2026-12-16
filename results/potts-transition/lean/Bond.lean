import Vectors
import Reorder
import Weight
import Flip
import Edges

/- Compare configurations differing on one
   bond. All spin restrictions and previously exposed bonds persist. -/
namespace Potts
open scoped Classical
variable {d q N : Nat} {t : Odds}

private theorem sumPerm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ h => simp [h]
  | swap x y l => simp [Nat.add_left_comm]
  | trans _ _ h g => exact h.trans g

private theorem sumScale {α : Type} (ws : List α) (a b : Nat) (X Y : α → Nat)
    (h : ∀ w, a * X w ≤ b * Y w) :
    a * (ws.map X).sum ≤ b * (ws.map Y).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h w) ih

private theorem oneBond {x : V d} {i : Fin d}
    (hw : wrap N x = x)
    (hp : ((worlds d q N).map (flipBond N x i)).Perm (worlds d q N))
    (hwgt : ∀ f : State d q, (f x).2 i = true →
      t.v * weight t N f ≤ t.u * weight t N (flipBond N x i f))
    (H : State d q → Prop) (keep : ∀ f, H f → H (flipBond N x i f)) :
    (t.u+t.v) * mass d q t N (fun f => H f ∧ (f x).2 i = true) ≤
      t.u * mass d q t N H := by
  let X (f : State d q) := @ite Nat (H f ∧ (f x).2 i = true) (Classical.propDecidable _) (weight t N f) 0
  let Y (f : State d q) := if H f ∧ (f x).2 i = false then weight t N f else 0
  have h : ∀ f, t.v * X f ≤ t.u * Y (flipBond N x i f) := by
    intro f
    unfold X Y
    split
    · next hg =>
      have hv : ((flipBond N x i f) x).2 i = false := by
        simp [flipBond, hw, flipVec, hg.2]
      simp only [keep f hg.1, hv, and_self, ↓reduceIte]
      exact hwgt f hg.2
    · simp
  have hh := sumScale (worlds d q N) t.v t.u X (Y ∘ flipBond N x i) h
  rw [← List.map_map, sumPerm (hp.map Y)] at hh
  have splitMass : mass d q t N H =
      ((worlds d q N).map X).sum + ((worlds d q N).map Y).sum := by
    unfold mass
    induction worlds d q N with
    | nil => simp
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hf : (if H f then weight t N f else 0) = X f + Y f := by
        cases he : (f x).2 i <;> simp [X,Y,he]
      rw [hf]
      omega
  rw [splitMass, Nat.add_mul, Nat.mul_add]
  exact Nat.add_le_add_left hh _

private theorem bonds {d q N : Nat} (t : Odds)
    (hw : ∀ z ∈ cube d N, wrap N z = z)
    (hp : ∀ x ∈ cube d N, ∀ i : Fin d,
      ((worlds d q N).map (flipBond N x i)).Perm (worlds d q N))
    (hwgt : ∀ x ∈ cube d N, ∀ (i : Fin d) (f : State d q), (f x).2 i = true →
      t.v * weight t N f ≤ t.u * weight t N (flipBond N x i f)) :
    BondPrice d q t N := by
  intro es H hn hm hs
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨x,i⟩ := e
    have hx := hm (x,i) (by simp)
    obtain ⟨he,hn'⟩ := List.nodup_cons.mp hn
    have hm' := fun z hz => hm z (List.mem_cons_of_mem (x,i) hz)
    have h := ih hn' hm'
    let G (f : State d q) := H f ∧ ∀ e ∈ es, (f e.1).2 e.2 = true
    have keep : ∀ f, G f → G (flipBond N x i f) := by
      intro f hf
      refine ⟨hs f _ (fun _ => rfl) hf.1, ?_⟩
      rintro ⟨y,j⟩ hy
      have ho := hf.2 (y,j) hy
      change (f y).2 j = true at ho
      have hw' : wrap N y = y := hw y (hm' (y,j) hy)
      by_cases hxy : y = x
      · subst y
        have hj : j ≠ i := by intro heq; subst j; contradiction
        simp [flipBond, hw', flipVec, hj, ho]
      · simp [flipBond, hw', hxy, ho]
    have hc := oneBond (hw x hx) (hp x hx i) (hwgt x hx i) G keep
    have hEq : (fun f : State d q => H f ∧ ∀ e ∈ (x,i)::es, (f e.1).2 e.2 = true) =
        (fun f => G f ∧ (f x).2 i = true) := by
      funext f
      simp only [G, List.forall_mem_cons, and_left_comm, and_comm]
    rw [hEq, List.length_cons, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    apply Nat.le_of_eq
    ac_rfl

theorem bondPrice (d q : Nat) (t : Odds) (N : Nat) : BondPrice d q t N :=
  bonds t (fun _ hz => wrapCube hz)
    (fun _ hx i => flipPerm hx i (flipVecPerm i))
    (fun _ hx i => flipWeight hx i (cubeNodup d N) (fun _ hz => wrapCube hz) t)

end Potts
