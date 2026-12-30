import Blocks
namespace LV
local instance : Std.Commutative (fun x y : Bool => x ^^ y) := ⟨Bool.xor_comm⟩

theorem normalize {n} {A : Board n} {s} (h : Factor A s) :
    ∃ r c : A.E → Bool, ∀ x y, A.has s x → ¬ A.has s y →
      D A s x y = (r x ^^ c y) := by
  obtain ⟨r,c,h⟩ := h
  refine ⟨fun x => r x ^^ A.f s ^^ A.f (A.del s x),
          fun y => c y ^^ A.f (A.ins s y), ?_⟩
  intro x y hx hy
  unfold D
  rw [h x y hx hy]
  dsimp only
  ac_rfl

theorem obstruction (B : Board 48) (h : Flag B) (hu : Covers B upper)
    (endCase : ∀ s, B.size s = 5 → ¬ Rows B s) :
    ∀ s, (join B pos).size s = 53 → ¬ Factor (join B pos) s := by
  rintro ⟨u,v⟩ size factor
  change B.size u + B.size v = 53 at size
  have bu := h.bound u
  have bv := h.bound v
  obtain ⟨a,ha⟩ := h.inside u (by omega)
  obtain ⟨b,hb⟩ := h.inside v (by omega)
  obtain ⟨r,c,F⟩ := normalize factor
  have L (x y) (hx : B.has u x) (hy : ¬ B.has u y) :
      D B u x y = (r (.inl x) ^^ c (.inl y)) := by
    have e := F (.inl x) (.inl y) hx hy
    rw [leftBlock pos h.toRegular u v x y hx hy] at e
    simpa only [ll, pos, Bool.false_xor] using e
  have R (x y) (hx : B.has v x) (hy : ¬ B.has v y) :
      D B v x y = (r (.inr x) ^^ c (.inr y)) := by
    have e := F (.inr x) (.inr y) hx hy
    rw [rightBlock pos h.toRegular u v x y hx hy] at e
    simpa only [rr, pos, Bool.false_xor] using e
  have LR (x y) (hx : B.has u x) (hy : ¬ B.has v y) :
      (r (.inl x) ^^ c (.inr y)) = false :=
    (F (.inl x) (.inr y) hx hy).symm.trans (lrBlock pos h.toRegular u v x y hx hy)
  have RL (x y) (hx : B.has v x) (hy : ¬ B.has u y) :
      (r (.inr x) ^^ c (.inl y)) = true :=
    (F (.inr x) (.inl y) hx hy).symm.trans (rlBlock pos h.toRegular u v x y hx hy)
  have leftCols (y) (hy : ¬ B.has u y) : c (.inl y) = (r (.inr b) ^^ true) :=
    move (RL b y hb hy)
  have rightCols (y) (hy : ¬ B.has v y) : c (.inr y) = (r (.inl a) ^^ false) :=
    move (LR a y ha hy)
  by_cases iu : B.size u = 5
  · apply endCase u iu
    intro x y z hx hy hz
    rw [L x y hx hy, L x z hx hz, leftCols y hy, leftCols z hz]
  by_cases iv : B.size v = 5
  · apply endCase v iv
    intro x y z hx hy hz
    rw [R x y hx hy, R x z hx hz, rightCols y hy, rightCols z hz]
  obtain ⟨s,hs⟩ := h.outside u (by omega)
  obtain ⟨t,ht⟩ := h.outside v (by omega)
  have l := hu u (r (.inl a) ^^ (r (.inr b) ^^ true)) (by
    intro x y hx hy
    have e : r (.inl x) = r (.inl a) :=
      Bool.xor_left_inj.mp ((LR x t hx ht).trans (LR a t ha ht).symm)
    rw [L x y hx hy, e, leftCols y hy])
  have q := hu v (r (.inr b) ^^ (r (.inl a) ^^ false)) (by
    intro x y hx hy
    have e : r (.inr x) = r (.inr b) :=
      Bool.xor_left_inj.mp ((RL x s hx hs).trans (RL b s hb hs).symm)
    rw [R x y hx hy, e, rightCols y hy])
  have lu := l.1 (by omega)
  have lv := q.1 (by omega)
  have eu := l.2 lu (by omega)
  have ev := q.2 lv (by omega)
  rw [← Bool.xor_assoc] at eu
  rw [Bool.xor_false, Bool.xor_comm] at ev
  rw [ev] at eu
  contradiction

#print axioms obstruction
end LV
