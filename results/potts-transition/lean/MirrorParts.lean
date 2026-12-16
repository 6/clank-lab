import MirrorGeometry
import MirrorSpins
import Mirrors
import TransferWorlds

/- The same four classes of bonds for every
   symmetric edge cost, including shift disagreements. -/
namespace Potts.Cut
open SliceFinite
variable {d N : Nat} {α : Type}

def cost (N : Nat) (D : α → α → Nat) (f : V d → α) (e : Edge d) :=
  D (f e.1) (f (tip N e))

def charge (N : Nat) (D : α → α → Nat) (f : V d → α) :=
  ((edges d N).map (cost N D f)).sum

namespace Mirror
variable (M : Mirror d N)

def flat (e : Edge d) : Prop := M.a e.1 = 0 ∧ M.a (tip N e) = 0
def side (x y : Int) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ (0 < x ∨ 0 < y)
def across (e : Edge d) : Prop := 0 < M.a e.1 ∧ M.a (tip N e) < 0

open scoped Classical
noncomputable def planeCost (D : α → α → Nat) (p : V d → α) :=
  ((edges d N).map fun e => if M.flat e then cost N D p e else 0).sum

noncomputable def inside (D : α → α → Nat) (u : V d → α) :=
  ((edges d N).map fun e => if side (M.a e.1) (M.a (tip N e)) then cost N D u e else 0).sum

noncomputable def cutEdges := (edges d N).filter fun e => decide (M.across e)

def Fits (f p l r : V d → α) : Prop :=
  ∀ x ∈ cube d N, (M.a x = 0 → f x = p x) ∧
    (0 ≤ M.a x → f x = l x ∧ f (M.m x) = r x)

theorem fit_splice (p l r : V d → α) :
    M.Fits (splice M.m M.a p l r) p
      (splice M.m M.a p l l) (splice M.m M.a p r r) := by
  intro x hx
  simp only [splice, M.neg x hx, M.inv x hx]
  by_cases h : M.a x = 0
  · simp [h, M.fix x hx h]
  · split <;> grind

private theorem filter_sum (es : List (Edge d)) (w : Edge d → Nat) :
    ((es.filter fun e => decide (M.across e)).map w).sum =
      (es.map fun e => if M.across e then w e else 0).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => by_cases he : M.across e <;> simp [he,ih]

private theorem reverseSide (e : Edge d) (he : e ∈ edges d N) (D : α → α → Nat)
    (sym : ∀ x y, D x y = D y x) (f : V d → α) :
    (if side (-M.a (M.flip e).1) (-M.a (tip N (M.flip e))) then
       cost N D f (M.flip e) else 0) =
    (if side (M.a e.1) (M.a (tip N e)) then
       D (f (M.m e.1)) (f (M.m (tip N e))) else 0) := by
  have hx := M.neg _ ((mem_edges e).mp he)
  have hy := M.neg (tip N e) (Transfer.wrapMem _ _)
  unfold cost
  rcases M.ends e he with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b,hx,hy] <;> simp only [Int.neg_neg]
  rw [sym,show side (M.a (tip N e)) (M.a e.1) = side (M.a e.1) (M.a (tip N e)) by
    unfold side; apply propext; omega]

theorem formula (D : α → α → Nat) (sym : ∀ x y, D x y = D y x)
    {f p l r : V d → α} (h : M.Fits f p l r) :
    charge N D f = M.planeCost D p + M.inside D l + M.inside D r +
      (M.cutEdges.map fun e => D (l e.1) (r e.1)).sum := by
  let negCost := fun e : Edge d =>
    if side (-M.a e.1) (-M.a (tip N e)) then cost N D f e else 0
  have hn : M.inside D r = ((edges d N).map negCost).sum := by
    rw [← Transfer.sumPerm M.perm negCost, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    unfold Function.comp negCost
    rw [M.reverseSide e he D sym f]
    split
    next hs =>
      rw [((h _ ((mem_edges e).mp he)).2 hs.1).2,
        ((h (tip N e) (Transfer.wrapMem _ _)).2 hs.2.1).2]
      rfl
    rfl
  rw [hn,cutEdges,filter_sum,planeCost,inside,← sum_add,← sum_add,← sum_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have hx := h _ ((mem_edges e).mp he)
  have hy := h (tip N e) (Transfer.wrapMem _ _)
  have hc := M.cross e he
  unfold negCost cost flat side across
  by_cases ha : 0 < M.a e.1 ∧ M.a (tip N e) < 0
  · have ht := (hc (.inl ha)).2
    have hl := hx.2 (by omega)
    rw [ht] at hl
    simp [hl,ha,show ¬ 0 ≤ M.a (tip N e) by omega,
      show M.a e.1 ≠ 0 by omega] <;> omega
  · grind

theorem Fits.combine {β γ : Type} {M : Mirror d N} {f p l r : V d → α}
    {x y u v : V d → β} (hf : M.Fits f p l r) (hx : M.Fits x y u v)
    (g : α → β → γ) :
    M.Fits (fun z => g (f z) (x z)) (fun z => g (p z) (y z))
      (fun z => g (l z) (u z)) (fun z => g (r z) (v z)) := by
  intro z hz
  have := hf z hz
  have := hx z hz
  grind

noncomputable def copy {m : Nat} (f : V d → Fin (m+1)) (plus : Bool) (x : V d) :=
  if x ∈ cube d N then
    if (if plus then 0 ≤ M.a x else M.a x ≤ 0) then f x else f (M.m x)
  else 0

theorem copies {m : Nat} (f : V d → Fin (m+1)) :
    M.Fits f f (M.copy f true) (M.copy f false) ∧
    M.Fits (M.copy f true) f (M.copy f true) (M.copy f true) ∧
    M.Fits (M.copy f false) f (M.copy f false) (M.copy f false) := by
  refine ⟨?_,?_,?_⟩ <;> intro x hx <;>
    simp only [copy,hx,M.mem x hx,ite_true,Bool.false_eq_true,ite_false,
      M.neg x hx, M.inv x hx] <;> have := M.fix x hx <;> grind

end Mirror
end Potts.Cut
