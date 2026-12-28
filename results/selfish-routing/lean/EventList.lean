import Distant

/-! Change from walk indices to labels once, for both charges. -/
namespace Traffic.V2.Schedule
open Finset Curl
noncomputable section
variable {g : Grid} {α : Type} (C : Config g α) (B : Stage) (x : Fin g.m → α)

theorem row_label {j : ℕ} (hj : j < (steps C B x).length) :
    (path C B x).row j = beforeKey C B x (steps C B x)[j] := by
  let L := steps C B x
  have ha : L[j] ∈ E C x := by
    rw [← Keys.listed (E C x) C.D B.k (y C x) B.v, List.mem_toFinset]
    exact List.getElem_mem hj
  have hn : L.Nodup := Keys.nodup ..
  have he : L = L.take j ++ L[j] :: L.drop (j+1) :=
    (List.take_append_drop j L).symm.trans
      (by rw [List.drop_eq_getElem_cons hj])
  rw [he] at hn
  rw [← before_eq_beforeKey B ha, ← after C B x hj.le, sites, ← List.map_take]
  change _ = PairGain.before _ _ _ L _
  conv_rhs => arg 4; rw [he]
  rw [PairGain.before_eq _ _ _ hn]

theorem sum_rows (f : Keys.Label g.m → Profile g.m → ℝ) :
    (∑ j ∈ range (path C B x).count, f (Stairs.label g (steps C B x) j)
      ((path C B x).row j)) = ∑ e ∈ E C x, f e (beforeKey C B x e) := by
  have eq := Stairs.sum_prefix g (steps C B x)
    (fun a => f a (beforeKey C B x a)) (Keys.nodup ..) (le_refl _)
  rw [List.take_length, steps, Keys.listed] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun j hj => ?_
  have hl : j < (steps C B x).length := mem_range.mp hj
  rw [row_label C B x hl, Stairs.label_eq _ _ hl]
  exact congrArg (fun a => f a (beforeKey C B x a)) (Stairs.label_eq _ _ hl).symm

def priceStep (P : Profile g.m → Profile g.m) (e : Keys.Label g.m) (i : Fin g.m) :=
  delta e.1 C.τ (fun p => P p i) (beforeKey C B x e)

theorem own_sum (P : Profile g.m → Profile g.m) :
    (∑ j ∈ range (path C B x).count, (path C B x).charge P j) =
      ∑ e ∈ E C x, keep C B x e *
        ((beforeKey C B x e e.1 + C.τ) * priceStep C B x P e e.1) := by
  refine Eq.trans ?_ (sum_rows C B x (fun e p => keep C B x e *
    ((p e.1 + C.τ) * delta e.1 C.τ (fun q => P q e.1) p)))
  refine sum_congr rfl fun j hj => ?_
  rw [Walk.charge, Walk.next]
  simp only [path, Stairs.walk, Pi.add_apply, delta, bump, ↓reduceIte]

theorem later_sum (P : Profile g.m → Profile g.m) :
    (∑ j ∈ range (path C B x).count, (path C B x).future P j) =
      ∑ e ∈ E C x, keep C B x e * ∑ i, if e.1 < i then
        beforeKey C B x e i * priceStep C B x P e i else 0 := by
  refine Eq.trans ?_ (sum_rows C B x (fun e p => keep C B x e *
    ∑ i, if e.1 < i then p i * delta e.1 C.τ (fun q => P q i) p else 0))
  refine sum_congr rfl fun j _ => ?_
  rw [Walk.future, Walk.next]
  rfl

end
end Traffic.V2.Schedule

#print axioms Traffic.V2.Schedule.row_label
#print axioms Traffic.V2.Schedule.own_sum
#print axioms Traffic.V2.Schedule.later_sum
