import Thermal
import Reflection

/- Enumerate the spins across a reflecting cut. -/
namespace Potts.Cut
open SliceFinite
open scoped Classical

variable {d q N : Nat}

noncomputable def spins (q : Nat) (hq : 0 < q) (ks : List (V d)) :=
  assignments (List.finRange q) (fun (_ : V d) => (⟨0, hq⟩ : Fin q)) ks

def splice {α : Type} (m : V d → V d) (a : V d → Int) (p l r : V d → α) (x : V d) :=
  if a x = 0 then p x else if 0 < a x then l x else r (m x)

private noncomputable def restrict (hq : 0 < q) (ks : List (V d))
    (f : V d → Fin q) (x : V d) : Fin q :=
  if x ∈ ks then f x else ⟨0, hq⟩

private theorem mem_spins (hq : 0 < q) {ks : List (V d)} {f : V d → Fin q} :
    f ∈ spins q hq ks ↔ ∀ x, x ∉ ks → f x = ⟨0, hq⟩ :=
  mem_assignments List.mem_finRange

private theorem restrict_mem (hq : 0 < q) (ks : List (V d)) (f : V d → Fin q) :
    restrict hq ks f ∈ spins q hq ks :=
  (mem_spins hq).2 (fun x hx => by simp [restrict, hx])

private theorem restrict_eq (hq : 0 < q) {ks : List (V d)} {f g : V d → Fin q}
    (hf : f ∈ spins q hq ks) (h : ∀ x ∈ ks, g x = f x) :
    restrict hq ks g = f := by
  funext x
  by_cases hx : x ∈ ks
  · simpa [restrict, hx] using h x hx
  · simp [restrict, hx, (mem_spins hq).1 hf x hx]

private def cross {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

private theorem mem_cross {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x, y) ∈ cross xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [cross, List.mem_flatMap, List.mem_map]

private theorem nodup_map_on {α β : Type} {xs : List α} (h : xs.Nodup) (f : α → β)
    (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  change (xs.map f).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  exact h.imp_of_mem fun {x y} hx hy hne he => hne (hf x hx y hy he)

private theorem nodup_cross {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (cross xs ys).Nodup := by
  change (cross xs ys).Pairwise (· ≠ ·)
  rw [cross, List.pairwise_flatMap]
  refine ⟨fun x _ => nodup_map_on hy (fun y => (x, y)) ?_, ?_⟩
  · exact fun y _ z _ h => congrArg Prod.snd h
  · apply hx.imp
    intro x z hne u hu v hv h
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
    exact hne (congrArg Prod.fst h)

private theorem total_map {α β : Type} (xs : List α) (f : α → β) (w : β → Rat) :
    total (xs.map f) w = total xs (fun x => w (f x)) := by
  simp [total, List.map_map, Function.comp_def]

private theorem total_flatMap {α β : Type} (xs : List α) (ys : α → List β) (w : β → Rat) :
    total (xs.flatMap ys) w = total xs (fun x => total (ys x) w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [total, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, Rat.zero_add] using
      congrArg (fun r => total (ys x) w + r) ih

private theorem total_cross {α β : Type} (xs : List α) (ys : List β) (w : α × β → Rat) :
    total (cross xs ys) w = total xs (fun x => total ys (fun y => w (x, y))) := by
  simp only [cross, total_flatMap, total_map]

private theorem total_perm {α : Type} {xs ys : List α} (h : xs.Perm ys) (w : α → Rat) :
    total xs w = total ys w := by
  induction h with
  | nil => rfl
  | cons x _ ih => simpa [total] using congrArg (fun t => w x + t) ih
  | swap x y xs => simp only [total, List.map_cons, List.sum_cons]; ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem enumerate (hq : 0 < q) (m : V d → V d) (a : V d → Int)
    (hm : ∀ x ∈ cube d N, m x ∈ cube d N)
    (hi : ∀ x ∈ cube d N, m (m x) = x)
    (ha : ∀ x ∈ cube d N, a (m x) = -a x)
    (w : (V d → Fin q) → Rat)
    (hw : ∀ f g, (∀ x ∈ cube d N, f x = g x) → w f = w g) :
    total (ensemble d q N hq) w =
    total (spins q hq ((cube d N).filter fun x => a x == 0)) fun p =>
    total (spins q hq ((cube d N).filter fun x => decide (0 < a x))) fun l =>
    total (spins q hq ((cube d N).filter fun x => decide (0 < a x))) fun r =>
      w (splice m a p l r) := by
  let cell := cube d N
  let plane := cell.filter fun x => a x == 0
  let pos := cell.filter fun x => decide (0 < a x)
  let planes := spins q hq plane
  let halves := spins q hq pos
  let triples := cross planes (cross halves halves)
  let glue := fun (t : (V d → Fin q) × (V d → Fin q) × (V d → Fin q)) =>
    restrict hq cell (splice m a t.1 t.2.1 t.2.2)
  let cut := fun (f : V d → Fin q) =>
    (restrict hq plane f, restrict hq pos f, restrict hq pos (f ∘ m))
  have onPlane (x : V d) : x ∈ plane ↔ x ∈ cell ∧ a x = 0 := by simp [plane]
  have onPos (x : V d) : x ∈ pos ↔ x ∈ cell ∧ 0 < a x := by simp [pos]
  have cut_glue (t) (ht : t ∈ triples) : cut (glue t) = t := by
    rcases t with ⟨p, l, r⟩
    simp only [triples, mem_cross] at ht
    obtain ⟨hp, hl, hr⟩ := ht
    have ep : restrict hq plane (glue (p, l, r)) = p := by
      apply restrict_eq hq hp
      intro x hx
      obtain ⟨hx, hz⟩ := (onPlane x).1 hx
      simp [glue, restrict, splice, hx, hz]
    have el : restrict hq pos (glue (p, l, r)) = l := by
      apply restrict_eq hq hl
      intro x hx
      obtain ⟨hx, hpos⟩ := (onPos x).1 hx
      have hn : a x ≠ 0 := by omega
      simp [glue, restrict, splice, hx, hn, hpos]
    have er : restrict hq pos (glue (p, l, r) ∘ m) = r := by
      apply restrict_eq hq hr
      intro x hx
      obtain ⟨hx, hpos⟩ := (onPos x).1 hx
      have hs := ha x hx
      have hneg : a (m x) < 0 := by omega
      have hn : a (m x) ≠ 0 := by omega
      have hnp : ¬ 0 < a (m x) := by omega
      have hmx : m x ∈ cell := hm x hx
      simp [glue, restrict, splice, hmx, hn, hnp, hi x hx]
    change (_, _, _) = (p, l, r)
    rw [ep, el, er]
  have glue_cut (f) (hf : f ∈ spins q hq cell) : glue (cut f) = f := by
    apply restrict_eq hq hf
    intro x hx
    by_cases hz : a x = 0
    · have hplane := (onPlane x).2 ⟨hx, hz⟩
      simp [cut, splice, hz, restrict, hplane]
    by_cases hp : 0 < a x
    · have hpos := (onPos x).2 ⟨hx, hp⟩
      simp [cut, splice, hz, hp, restrict, hpos]
    · have hs := ha x hx
      have hmp : 0 < a (m x) := by omega
      have hpos := (onPos (m x)).2 ⟨hm x hx, hmp⟩
      simp [cut, splice, hz, hp, restrict, hpos, hi x hx]
  have hperm : (spins q hq cell).Perm (triples.map glue) := by
    have hcolors := List.nodup_finRange q
    have hcell := cubeNodup d N
    have hplanes : planes.Nodup := assignments_nodup hcolors (hcell.filter _)
    have hhalves : halves.Nodup := assignments_nodup hcolors (hcell.filter _)
    have htriples : triples.Nodup := nodup_cross hplanes (nodup_cross hhalves hhalves)
    have hglues := nodup_map_on htriples glue fun s hs t ht he =>
      (cut_glue s hs).symm.trans ((congrArg cut he).trans (cut_glue t ht))
    apply (List.perm_ext_iff_of_nodup (assignments_nodup hcolors hcell) hglues).2
    intro f
    constructor
    · intro hf
      exact List.mem_map.mpr ⟨cut f, mem_cross.mpr
        ⟨restrict_mem hq plane f, mem_cross.mpr
          ⟨restrict_mem hq pos f, restrict_mem hq pos (f ∘ m)⟩⟩, glue_cut f hf⟩
    · intro hf
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
      exact restrict_mem hq cell _
  have weight (t) : w (glue t) = w (splice m a t.1 t.2.1 t.2.2) := by
    apply hw
    intro x hx
    simp [glue, restrict, show x ∈ cell from hx]
  change total (spins q hq cell) w = total planes (fun p =>
    total halves (fun l => total halves (fun r => w (splice m a p l r))))
  rw [total_perm hperm w, total_map]
  simp only [weight, triples, total_cross]

end Potts.Cut
