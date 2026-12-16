import FlowLayers

/- Parallel moves may traverse one bond in either direction. -/
namespace Potts.FlowTest
open Cut Network
variable {α ε : Type} [DecidableEq ε]

def load (xs : List α) (edge : α → ε) (g : α → Rat) (e : ε) :=
  total xs (fun x => if e = edge x then g x else 0)

theorem pair_load (es : List ε) (he : es.Nodup) (xs : List α) (edge : α → ε)
    (g : α → Rat) (v : ε → Rat) (hs : ∀ x ∈ xs, edge x ∈ es) :
    dot es (load xs edge g) v = total xs (fun x => g x * v (edge x)) := by
  induction xs with
  | nil =>
    clear he hs
    induction es <;> simp_all [dot,load,total,Rat.zero_mul,Rat.zero_add]
  | cons x xs ih =>
    have hh := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    change total es _ = g x * v (edge x) + total xs _
    rw [← hh,Rat.add_comm]
    apply atOne es (edge x) he (hs x (by simp))
    intro e _
    by_cases h : e = edge x <;> simp [load,total,h,Rat.zero_add,Rat.add_zero] <;> grind

theorem load_bound (es : List ε) (he : es.Nodup) (xs : List α) (edge : α → ε)
    (g m : α → Rat) (P : Rat) (hs : ∀ x ∈ xs, edge x ∈ es)
    (hm : ∀ x ∈ xs, -m x ≤ g x ∧ g x ≤ m x)
    (hp : ∀ e ∈ es, load xs edge m e ≤ P) :
    dot es (load xs edge g) (load xs edge g) ≤ P * total xs m := by
  have h (e : ε) : -load xs edge m e ≤ load xs edge g e ∧
      load xs edge g e ≤ load xs edge m e := by
    clear hp hs
    induction xs with
    | nil => simp [load,total]
    | cons x xs ih =>
      have := hm x (by simp)
      have := ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
      by_cases hx : e = edge x <;> simp only [load,total,List.map_cons,List.sum_cons,hx,
        ↓reduceIte] at * <;> grind
  rw [pair_load es he xs edge g _ hs,linear]
  let v := load xs edge g
  have step (x : α) (hx : x ∈ xs) : g x * v (edge x) ≤ P * m x := by
    have := hm x hx
    have := hp _ (hs x hx)
    have := h (edge x)
    unfold v
    have ha : 0 ≤ m x - g x := by grind
    have hb : 0 ≤ m x + g x := by grind
    have hc : 0 ≤ P + load xs edge g (edge x) := by grind
    have hd : 0 ≤ P - load xs edge g (edge x) := by grind
    have := Rat.mul_nonneg ha hc
    have := Rat.mul_nonneg hb hd
    grind
  change total xs (fun x => g x * v (edge x)) ≤ _
  clear hs hp hm h
  generalize v = u at *
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have := step x (by simp)
    have := ih (fun y hy => step y (List.mem_cons_of_mem _ hy))
    simp only [total,List.map_cons,List.sum_cons] at *
    grind

#print axioms pair_load
#print axioms load_bound
end Potts.FlowTest
