import MarkedKeys

/-! The separation test need only look at *other sites*. Distinct
steps of either participant are too far apart to matter. -/
namespace Traffic.V2.Schedule
open Finset
noncomputable section
variable {g : Grid} {α : Type} (C : Config g α) (x : Fin g.m → α)

def fineClock : Prop :=
  0 < C.ν ∧ (10 * (g.m:ℝ) + 1) * C.ν * (C.L * C.τ) < C.τ

/-- Either participant may serve as the fixed event in a charge. -/
structure Crossing (k j : ℕ) (a b : Keys.Label g.m) : Prop where
  left : a ∈ E C x
  right : b ∈ E C x
  later : b.1 < a.1
  same : Margins.block C.D k a.1 = Margins.block C.D k b.1
  pos : 0 < keyTime C x j b - keyTime C x j a
  small : keyTime C x j b - keyTime C x j a ≤ ((a.1.val : ℝ) - b.1.val) * C.ν
  clear : ∃ w, (w = a ∨ w = b) ∧ ∀ c ∈ E C x, c.1 ≠ a.1 → c.1 ≠ b.1 →
    3 * (g.m:ℝ) * C.ν < |keyTime C x j c - keyTime C x j w|

variable {C x} {k j : ℕ} {a b c e : Keys.Label g.m}

theorem same_site_gap (r : Regular C) (hf : fineClock C)
    (ha : a ∈ E C x) (hc : c ∈ E C x) (he : c.1 = a.1) (hn : c ≠ a) :
    10 * (g.m:ℝ) * C.ν < |keyTime C x j c - keyTime C x j a| := by
  have gap := Band.roundedLog_distinct
    (mem_Icc.mpr ((memE C x a).mp ha).1.2) (mem_Icc.mpr ((memE C x c).mp hc).1.2)
    (fun h => hn (Prod.ext he h.symm)) r.ht hf.1 hf.2
  unfold keyTime y
  rw [he, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
  exact gap

theorem Crossing.width (h : Crossing C x k j a b) (hf : fineClock C) :
    keyTime C x j b - keyTime C x j a ≤ (g.m:ℝ) * C.ν := by
  refine h.small.trans (mul_le_mul_of_nonneg_right ?_ hf.1.le)
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr a.1.isLt.le)

theorem Crossing.close (h : Crossing C x k j a b) (r : Regular C) (hf : fineClock C)
    (hc : c ∈ E C x) (hl : keyTime C x j a - (g.m:ℝ)*C.ν ≤ keyTime C x j c)
    (hu : keyTime C x j c ≤ keyTime C x j b + (g.m:ℝ)*C.ν) : c = a ∨ c = b := by
  have hd := h.width hf
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) g.m) hf.1.le
  by_contra! bad
  by_cases ha : c.1 = a.1
  · have gap := same_site_gap (j := j) r hf h.left hc ha bad.1
    rw [lt_abs] at gap
    rcases gap with t | t <;> linarith
  by_cases hb : c.1 = b.1
  · have gap := same_site_gap (j := j) r hf h.right hc hb bad.2
    rw [lt_abs] at gap
    rcases gap with t | t <;> linarith
  obtain ⟨w,hw,hw'⟩ := h.clear
  have gap := hw' c hc ha hb
  rw [lt_abs] at gap
  rcases hw with rfl | rfl <;> rcases gap with t | t <;> linarith

theorem Crossing.marked (h : Crossing C x k j a b) (r : Regular C) (hf : fineClock C) :
    Marked C x k j a b := by
  refine ⟨h.left, h.right, h.later, h.same, h.pos, h.small, ?_⟩
  rintro c hc ⟨hlo,hhi⟩
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) g.m) hf.1.le
  exact h.close r hf hc ((sub_le_self _ nn).trans hlo) (hhi.trans (le_add_of_nonneg_right nn))

theorem Crossing.unique (h : Crossing C x k j a b) (s : Crossing C x k j c e)
    (r : Regular C) (hf : fineClock C)
    (hit : a = c ∨ a = e ∨ b = c ∨ b = e) : (a,b) = (c,e) := by
  have hlt := h.pos
  have slt := s.pos
  have hd := s.width hf
  have left : keyTime C x j a ≤ keyTime C x j e := by
    rcases hit with rfl | rfl | rfl | rfl <;> linarith
  have right : keyTime C x j c ≤ keyTime C x j b := by
    rcases hit with rfl | rfl | rfl | rfl <;> linarith
  have hc := h.close r hf s.left (by linarith) (by linarith)
  have he := h.close r hf s.right (by linarith) (by linarith)
  rcases hc with rfl | rfl <;> rcases he with rfl | rfl <;> first | rfl | exfalso; linarith

theorem separate_crossings (r : Regular C) (hf : fineClock C)
    (S : Finset (Keys.Label g.m × Keys.Label g.m))
    (h : ∀ p ∈ S, Crossing C x k j p.1 p.2) : PairGain.Separate S := by
  rintro p hp q hq hn
  have hne : ¬ (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) :=
    fun he => hn ((h p hp).unique (h q hq) r hf he)
  simpa only [not_or] using hne

end
end Traffic.V2.Schedule

#print axioms Traffic.V2.Schedule.same_site_gap
#print axioms Traffic.V2.Schedule.Crossing.marked
#print axioms Traffic.V2.Schedule.Crossing.unique
#print axioms Traffic.V2.Schedule.separate_crossings
