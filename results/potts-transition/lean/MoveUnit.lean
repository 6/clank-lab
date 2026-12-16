import FlowBatch
import FlowCount

namespace Potts.FlowTest
open Cut Network SliceFinite

def Link {d : Nat} (N : Nat) (B fee : Rat) (f g : (V d → Rat) → Rat) : Prop :=
  ∃ ls : List (Layer (Edge d)), total ls Layer.fee ≤ fee ∧
    (∀ l ∈ ls, 0 < l.fee ∧ dot (edges d N) l.current l.current ≤ B * l.fee * l.fee) ∧
    ∀ p : V d → Rat, dot (edges d N) (current ls) (diff N p) =
      g (fun x => p (wrap N x)) - f (fun x => p (wrap N x))

def paySites {d : Nat} (m : Rat) (xs : List (V d)) (p : V d → Rat) := m * total xs p

private theorem undo_step {d : Nat} (z : V d) (j : Fin d) (s : Int) :
    step (step z j s) j (-s) = z := by
  funext k
  by_cases h : j = k <;> simp [step, h, Int.add_neg_cancel_right]

private theorem total_const {α : Type} (xs : List α) (m : Rat) :
    total xs (fun _ => m) = (xs.length : Rat) * m := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    change m + total xs (fun _ => m) = ((xs.length + 1 : Nat) : Rat) * m
    rw [ih, Rat.natCast_add, Rat.add_mul]
    simp [Rat.add_comm]

private theorem load_const {α ε : Type} [DecidableEq ε]
    (xs : List α) (edge : α → ε) (m : Rat) (e : ε) :
    load xs edge (fun _ => m) e = ((xs.filter fun a => decide (e = edge a)).length : Rat) * m := by
  rw [← total_const]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (if e = edge a then m else 0) + load xs edge (fun _ => m) e = _
    by_cases h : e = edge a
    · rw [ite_eq_left h, List.filter_cons_of_pos (by simp [h])]
      exact congrArg (m + ·) ih
    · rw [ite_eq_right h, Rat.zero_add, List.filter_cons_of_neg (by simp [h]), ih]

open scoped Classical in
theorem unit_link {α : Type} {d N P : Nat} {B fee m : Rat}
    (xs : List α) (x y : α → V d) (i : α → Fin d) (forward : Bool)
    (hs : ∀ a ∈ xs, y a = x a ∨ y a = step (x a) (i a) (if forward then 1 else -1))
    (hpeak : ∀ z : V d, ∀ j : Fin d,
      (xs.filter fun a => decide (x a = z ∧ i a = j)).length ≤ P)
    (hw : ∀ a ∈ xs, ∀ b ∈ xs, wrap N (x a) = wrap N (x b) → x a = x b)
    (hm : 0 ≤ m) (hf : 0 < fee)
    (hc : (P : Rat) * m * (xs.length * m) ≤ B * fee * fee) :
    Link N B fee (paySites m (xs.map x)) (paySites m (xs.map y)) := by
  -- The positive bond has the same tail convention for every entry in the batch.
  let s : Int := if forward then 0 else -1
  let tail (a : α) := step (x a) (i a) s
  let edge (a : α) : Edge d := (wrap N (tail a), i a)
  let signed (a : α) : Rat := if y a = x a then 0 else if forward then m else -m
  have hmem (a : α) (_ : a ∈ xs) : edge a ∈ edges d N :=
    (mem_edges _).mpr (Transfer.wrapMem N _)
  have hkey (a : α) (ha : a ∈ xs) (b : α) (hb : b ∈ xs) :
      edge a = edge b ↔ x a = x b ∧ i a = i b := by
    constructor
    · intro h
      have hi : i a = i b := congrArg Prod.snd h
      have ht : wrap N (step (x a) (i a) s) = wrap N (step (x b) (i b) s) :=
        congrArg Prod.fst h
      rw [← hi] at ht
      have hx := Transfer.wrapStepCongr ht (i a) (-s)
      rw [undo_step, undo_step] at hx
      exact ⟨hw a ha b hb hx, hi⟩
    · rintro ⟨hx, hi⟩
      simp [edge, tail, hx, hi]
  have hload (e : Edge d) (_ : e ∈ edges d N) :
      load xs edge (fun _ => m) e ≤ (P : Rat) * m := by
    rw [load_const]
    apply Rat.mul_le_mul_of_nonneg_right _ hm
    rw [Rat.natCast_le_natCast]
    by_cases h : ∃ b ∈ xs, e = edge b
    · obtain ⟨b, hb, rfl⟩ := h
      have he : (xs.filter fun a => decide (edge b = edge a)) =
          xs.filter fun a => decide (x a = x b ∧ i a = i b) := by
        apply List.filter_congr
        intro a ha
        simp only [eq_comm (a := edge b), hkey a ha b hb]
      rw [he]
      exact hpeak (x b) (i b)
    · have he : (xs.filter fun a => decide (e = edge a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        simp [show e ≠ edge a from fun he => h ⟨a, ha, he⟩]
      rw [he]
      exact Nat.zero_le P
  have hsigned (a : α) (_ : a ∈ xs) : -m ≤ signed a ∧ signed a ≤ m := by
    by_cases h : y a = x a <;> cases forward <;> simp [signed, h] <;> grind
  let l : Layer (Edge d) := ⟨fee, load xs edge signed⟩
  refine ⟨[l], ?_, ?_, ?_⟩
  · simp [total, l, Rat.add_zero]
  · intro k hk
    have hk' : k = l := by simpa using hk
    subst k
    refine ⟨hf, Rat.le_trans (load_bound _ (edges_nodup d N) _ _ _ _ _ hmem hsigned hload) ?_⟩
    simpa only [total_const] using hc
  · intro p
    have hcurrent : current [l] = load xs edge signed := by
      funext e
      simp [current, total, l, Rat.add_zero]
    rw [hcurrent, pair_load _ (edges_nodup d N) _ _ _ _ hmem]
    have hpay (a : α) (ha : a ∈ xs) :
        signed a * diff N p (edge a) =
          m * (p (wrap N (y a)) - p (wrap N (x a))) := by
      by_cases h : y a = x a
      · simp [signed, h, Rat.zero_mul, Rat.sub_self, Rat.mul_zero]
      have hy := (hs a ha).resolve_left h
      have ht : wrap N (step (wrap N (tail a)) (i a) 1) =
          wrap N (step (tail a) (i a) 1) :=
        Transfer.wrapStepCongr (Transfer.wrapWrap N _) _ _
      change signed a * (p (wrap N (step (wrap N (tail a)) (i a) 1)) -
          p (wrap N (tail a))) = _
      rw [ht]
      cases forward
      · have hb : step (tail a) (i a) 1 = x a := undo_step (x a) (i a) (-1)
        change y a = tail a at hy
        have hsign : signed a = -m := by simp [signed, h]
        rw [hsign, hb, ← hy, Rat.neg_mul, ← Rat.mul_neg, Rat.neg_sub]
      · have hz : tail a = x a := by
          funext j
          simp [tail, s, step]
        have hsign : signed a = m := by simp [signed, h]
        have hy' : y a = step (x a) (i a) 1 := hy
        rw [hsign, hz, hy']
    rw [show total xs (fun a => signed a * diff N p (edge a)) =
        total xs (fun a => m * (p (wrap N (y a)) - p (wrap N (x a)))) from
      congrArg List.sum (List.map_congr_left hpay), ← linear]
    let py (a : α) := p (wrap N (y a))
    let px (a : α) := p (wrap N (x a))
    have hsum := Cut.add xs (fun a => py a - px a) px
    have he : (fun a => py a - px a + px a) = py := by
      funext a
      grind
    rw [he] at hsum
    change m * total xs (fun a => py a - px a) =
      m * total (xs.map y) (fun z => p (wrap N z)) -
      m * total (xs.map x) (fun z => p (wrap N z))
    simp only [total, List.map_map, Function.comp_def]
    change m * total xs (fun a => py a - px a) = m * total xs py - m * total xs px
    grind

theorem wrap_inj_near {d N : Nat} {a x y : V d}
    (hx : dist a x ≤ N) (hy : dist a y ≤ N) (h : wrap N x = wrap N y) : x = y := by
  let offset (z : V d) : V d := fun j => z j - a j
  have hm (z : V d) (hz : dist a z ≤ N) : offset z ∈ cube d N := by
    apply cube_dist
    rwa [shifted_dist]
  have he : wrap N (offset x) = wrap N (offset y) := by
    funext j
    change (x j - a j + N) % ((2 * N + 1 : Nat) : Int) - N =
      (y j - a j + N) % ((2 * N + 1 : Nat) : Int) - N
    rw [show x j - a j + N = (x j + N) + -a j by omega,
      show y j - a j + N = (y j + N) + -a j by omega,
      Int.add_emod (x j + N), Int.add_emod (y j + N), Transfer.wrapUnique h j]
  rw [wrapCube (hm x hx), wrapCube (hm y hy)] at he
  funext j
  have hj := congrFun he j
  change x j - a j = y j - a j at hj
  omega

end Potts.FlowTest
