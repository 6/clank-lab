import MoveUnit
import MoveFees
import MoveDefs

/- Composition of finite currents. -/
namespace Potts.FlowTest
open Cut Network SliceFinite
open scoped Classical
variable {d N Q s k : Nat}

variable {B c e m : Rat} {f g h : (V d → Rat) → Rat}

theorem Link.join (u : Link N B c f g) (v : Link N B e g h) :
    Link N B (c+e) f h := by
  obtain ⟨xs,hx,hu,hp⟩ := u
  obtain ⟨ys,hy,hv,hq⟩ := v
  refine ⟨xs ++ ys,?_,?_,?_⟩
  · rw [show total (xs ++ ys) Layer.fee = total xs Layer.fee + total ys Layer.fee by
      simp [total]]
    grind
  · intro l hl
    exact (List.mem_append.mp hl).elim (hu l) (hv l)
  · intro p
    have r : dot (edges d N) (current (xs ++ ys)) (diff N p) =
        dot (edges d N) (current xs) (diff N p) + dot (edges d N) (current ys) (diff N p) := by
      unfold dot
      change total _ _ = total _ _ + total _ _
      rw [add]
      simp [total,current,Rat.add_mul]
    rw [r,hp,hq]
    grind

theorem Link.mono (u : Link N B c f g) (he : c ≤ e) : Link N B e f g := by
  obtain ⟨ls,hc,hv,hp⟩ := u
  exact ⟨ls,Rat.le_trans hc he,hv,hp⟩

theorem Link.same (f : (V d → Rat) → Rat) : Link N B 0 f f := by
  refine ⟨[],Rat.le_refl,by simp,?_⟩
  intro p
  simp only [dot,current,total,List.map_nil,List.sum_nil,Rat.zero_mul,Rat.sub_self]
  induction edges d N <;> simp_all [Rat.zero_add]

theorem Link.parallel {u v : (V d → Rat) → Rat} (a : Link N B c f g) (b : Link N B e u v) :
    Link N B (c+e) (fun p => f p + u p) (fun p => g p + v p) := by
  obtain ⟨xs,hx,hu,hp⟩ := a
  obtain ⟨ys,hy,hv,hq⟩ := b
  apply Link.join (g := fun p => g p + u p)
  · exact ⟨xs,hx,hu,fun p => by rw [hp]; grind⟩
  · exact ⟨ys,hy,hv,fun p => by rw [hq]; grind⟩

theorem Link.adjust {u v : (V d → Rat) → Rat} (a : Link N B c f g)
    (eq : ∀ p, g p - f p = v p - u p) : Link N B c u v := by
  obtain ⟨xs,hx,hu,hp⟩ := a
  exact ⟨xs,hx,hu,fun p => (hp p).trans (eq _)⟩

theorem divpos' (hm : 0 < m) (hc : 0 < c) : 0 < m/c := by
  have h := Rat.div_mul_cancel (a := m) (show c ≠ 0 by grind)
  have := Rat.mul_nonneg (a := -(m/c)) (b := c)
  by_cases hn : 0 < m/c
  · exact hn
  · have := this (by grind) (by grind)
    grind

theorem divnn (hm : 0 ≤ m) (hc : 0 < c) : 0 ≤ m/c := by
  have := Rat.div_mul_cancel (a := m) (show c ≠ 0 by grind)
  exact Rat.le_of_mul_le_mul_right (by rw [Rat.zero_mul]; grind) hc

theorem unit_nn (hd : 1000000000 ≤ d) (k : Nat) : 0 ≤ unitMass d k :=
  divnn Rat.natCast_nonneg (Rat.natCast_pos.mpr (Nat.pow_pos (by omega)))

variable {α β : Type}
theorem block_bound {xs : List α} {ys : α → List β} {p : β → Bool} {q : α → Bool}
    {P : Nat} (hb : ∀ x ∈ xs, ((ys x).filter p).length ≤ P)
    (hs : ∀ x ∈ xs, ∀ y ∈ ys x, p y → q x) :
    ((xs.flatMap ys).filter p).length ≤ (xs.filter q).length * P := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => hb y (by simp [hy])) (fun y hy => hs y (by simp [hy]))
    simp only [List.flatMap_cons,List.filter_append,List.length_append,List.filter_cons]
    split
    · have := hb x (by simp)
      rw [List.length_cons,Nat.succ_mul]
      omega
    · rename_i hq
      rw [List.filter_eq_nil_iff.mpr (fun y hy hp => hq (hs x (by simp) y hy hp))]
      simpa using ht

theorem at_most_one {xs : List α} {p : α → Bool} (hn : xs.Nodup)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, p x → p y → x = y) : (xs.filter p).length ≤ 1 := by
  have hu := hn.filter p
  generalize he : xs.filter p = ys at *
  cases ys with
  | nil => simp
  | cons x ys =>
    cases ys with
    | nil => simp
    | cons y ys =>
      obtain ⟨hx,hp⟩ := List.mem_filter.mp (show x ∈ xs.filter p by rw [he]; simp)
      obtain ⟨hy,hq⟩ := List.mem_filter.mp (show y ∈ xs.filter p by rw [he]; simp)
      exact False.elim ((List.nodup_cons.mp hu).1 (by simp [h x hx y hy hp hq]))

theorem flat_length {xs : List α} {ys : α → List β} {l : Nat}
    (h : ∀ x ∈ xs, (ys x).length = l) : (xs.flatMap ys).length = xs.length * l := by
  rw [List.length_flatMap,List.map_congr_left (g := fun _ => l) h,List.map_const',
    List.sum_replicate_nat]

end Potts.FlowTest
