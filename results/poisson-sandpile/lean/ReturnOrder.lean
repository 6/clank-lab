import AxisScore

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}

structure Family (d : Nat) (hit : Int → Prop) where
  ι : Type
  B : ι → Box (Fin d)
  sep : Separated B 2
  D : Nat
  bound : ∀ a i, (B a i).hi - (B a i).lo ≤ D
  aligned : ∀ a i, (B a i).Aligned hit
  unique : ∀ a i u v, (B a i).Contains u → (B a i).Contains v →
    hit u → hit v → u = v

namespace Family
variable {hit : Int → Prop} (F : Family d hit)

def has (x : Site d) := Covered F.B x

def apex (a : F.ι) (i : Fin d) : Int :=
  if h : ∃ u, (F.B a i).Contains u ∧ hit u then h.choose else (F.B a i).lo

theorem in_apex (a : F.ι) (i : Fin d) : (F.B a i).Contains (F.apex a i) := by
  unfold apex; split
  · rename_i h; exact h.choose_spec.1
  · exact ⟨Int.le_refl _,(F.B a i).ordered⟩

theorem hit_apex (a : F.ι) {x : Site d} (hx : Inside (F.B a) x) (i : Fin d)
    (hi : hit (x i)) : F.apex a i = x i := by
  unfold apex; split
  · rename_i h
    exact F.unique a i _ _ h.choose_spec.1 (hx i) h.choose_spec.2 hi
  · rename_i h; exact (h ⟨x i,hx i,hi⟩).elim

def value (a : F.ι) (x : Site d) (i : Fin d) :=
  F.D - (x i - F.apex a i).natAbs

def rank (x : Site d) : Nat :=
  if h : Covered F.B x then score (F.value h.choose x) else 0

theorem cap (x : Site d) : F.rank x ≤ d * F.D := by
  unfold rank; split
  · apply score_cap; intro i; unfold value; omega
  · omega

theorem nearby {x y : Site d} {a b : F.ι} (hx : Inside (F.B a) x)
    (hy : Inside (F.B b) y) (near : ∀ i, x i - 1 ≤ y i ∧ y i ≤ x i + 1) : a = b := by
  exact byContradiction fun ne => by
    obtain ⟨i,far⟩ := F.sep ne hx hy
    specialize near i
    omega

theorem rank_eq {a : F.ι} {x : Site d} (hx : Inside (F.B a) x) :
    F.rank x = score (F.value a x) := by
  unfold rank; split
  · rename_i h
    rw [F.nearby h.choose_spec hx (by intro i; omega)]
  · rename_i h; exact (h ⟨a,hx⟩).elim

def prior (x y : Site d) := ¬F.has y ∨ F.rank y < F.rank x

theorem decreases {a : F.ι} {x : Site d} (hx : Inside (F.B a) x) (i : Fin d) (s : Bool)
    (away : (x i - F.apex a i).natAbs < (move x i s i - F.apex a i).natAbs) :
    F.prior x (move x i s) := by
  by_cases h : F.has (move x i s)
  · obtain ⟨b,hb⟩ := h
    have := F.nearby hx hb (step x i s).bounds
    subst b
    right
    rw [F.rank_eq hx,F.rank_eq hb]
    apply score_step (i := i)
    · have hv := hb i
      have ha := F.in_apex a i
      have hw := F.bound a i
      unfold Interval.Contains at hv ha
      unfold value
      omega
    · intro j hj; simp [value,move,hj]
  · exact Or.inl h

theorem directions {x : Site d} (hx : F.has x) (i : Fin d) :
    (∃ s, F.prior x (move x i s)) ∧ (hit (x i) → ∀ s, F.prior x (move x i s)) := by
  obtain ⟨a,ha⟩ := hx
  constructor
  · by_cases h : x i < F.apex a i
    · exact ⟨false,F.decreases ha i false (by simp [move]; omega)⟩
    · exact ⟨true,F.decreases ha i true (by simp [move]; omega)⟩
  · intro hi s
    apply F.decreases ha
    rw [F.hit_apex a ha i hi]
    cases s <;> simp [move] <;> omega

theorem protected_axis {x : Site d} (hx : ¬ F.has x) (i : Fin d) (hi : hit (x i)) :
    ¬LostOn F.B x i := by
  rintro ⟨y,st,a,ha⟩
  exact no_entry_on_hit (F.aligned a i) (fun hh => hx ⟨a,hh⟩) hi st ha

end Family

variable {hit : Int → Prop} (small large : Family d hit)

def deferred (x : Site d) := small.has x ∨ large.has x

def returnRank (x : Site d) :=
  if small.has x then d * large.D + 1 + small.rank x else large.rank x

def beforeReturn (x y : Site d) :=
  ¬deferred small large y ∨ returnRank small large y < returnRank small large x

theorem small_first {x y : Site d} (hx : small.has x) (hy : small.prior x y) :
    beforeReturn small large x y := by
  right
  unfold returnRank
  by_cases h : small.has y
  · simp [h,hx]; exact hy.resolve_left (not_not.mpr h)
  · have := large.cap y
    simp only [h,hx,↓reduceIte]
    omega

theorem large_first {x y : Site d} (hx : ¬small.has x) (clear : ¬small.has y)
    (hy : large.prior x y) : beforeReturn small large x y := by
  rcases hy with free|less
  · exact Or.inl (fun h => h.elim clear free)
  · right; simp only [returnRank,clear,hx,↓reduceIte,less]

theorem return_axes {x : Site d} (hx : deferred small large x) :
    (∀ i j, (¬ ∃ s, beforeReturn small large x (move x i s)) →
      (¬ ∃ s, beforeReturn small large x (move x j s)) → i = j) ∧
    (∀ i, hit (x i) → ∀ s, beforeReturn small large x (move x i s)) := by
  by_cases hs : small.has x
  · constructor
    · intro i j h _
      obtain ⟨s,g⟩ := (small.directions hs i).1
      exact (h ⟨s,small_first small large hs g⟩).elim
    · intro i hi s
      exact small_first small large hs ((small.directions hs i).2 hi s)
  · have hl := hx.resolve_left hs
    have loss (i : Fin d) (h : ¬ ∃ s, beforeReturn small large x (move x i s)) :
        LostOn small.B x i := by
      obtain ⟨s,g⟩ := (large.directions hl i).1
      refine ⟨_,step x i s,?_⟩
      exact byContradiction fun clear => h ⟨s,large_first small large hs clear g⟩
    constructor
    · intro i j hi hj
      exact lost_axis_unique small.sep (Int.le_refl _) hs (loss i hi) (loss j hj)
    · intro i hi s
      apply large_first small large hs _ ((large.directions hl i).2 hi s)
      exact fun bad => small.protected_axis hs i hi ⟨_,step x i s,bad⟩

theorem return_order (L n : Nat → Int) (E : Nat → Site d → Prop)
    (H : Nat → Int → Prop) (j r : Nat) (room : r+3 ≤ d)
    (S B : Family d (Hits (n j) (H (j+1)))) (eq : E j = deferred S B) :
    ∃ rank : Site d → Nat, ∀ x, E j x → Meets (grid L n E H) j (j+1) (r+2) x
      (fun y => ¬ E j y ∨ rank y < rank x) := by
  refine ⟨returnRank S B,?_⟩
  intro x hx
  rw [eq] at hx ⊢
  obtain ⟨loss,both⟩ := return_axes S B hx
  refine ⟨?_,both⟩
  let P := supplies (grid L n E H) (beforeReturn S B x) x
  have no (i : Fin d) (h : ¬P i) : ¬∃ s, beforeReturn S B x (move x i s) := by
    rintro ⟨s,g⟩
    cases s
    · exact h (.inl g)
    · exact h (.inr g)
  have bd := one_loss (P := P) (fun i k hi hk => loss i k (no i hi) (no k hk))
  change ((r+2:Nat):Int) ≤ total (bit P) (axes d)
  omega

#print axioms return_order
end
end Sandpile.Lattice
