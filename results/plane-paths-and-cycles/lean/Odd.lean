import Paths

namespace TwoAnchors
open Letter
variable {V : Type} {R : Ranks V} {o b : V} {S X : Finset V}
  {n c p m : ℕ} {t : Table V} {w : ℕ → V}

def zig (k i : ℕ) := if i%2 = 0 then i/2 else k+1+i/2
def low (i : ℕ) := (i+1)/2
def high (k i : ℕ) := k+1+i/2

theorem zigShift {k i : ℕ} (g : Chart R t) {x y : V} :
    Hit t (w (zig k i)) (w (zig k (i+1))) x y ↔ Hit t (w (low i)) (w (high k i)) x y := by
  by_cases h : i%2 = 0
  · rw [show zig k i = low i by unfold zig low; split <;> omega,
        show zig k (i+1) = high k i by unfold zig high; split <;> omega]
  · rw [show zig k i = high k i by unfold zig high; split <;> omega,
        show zig k (i+1) = low i by unfold zig low; split <;> omega,g.flip]

theorem Sheet.turns (s : Sheet R t n o b X) (h : Mono R t n o b Z X)
    (sub : X ⊆ S) (k : ℕ) (hk : 0 < k) (size : 2*k < X.card) :
    ∃ v, Loop S t v (2*k) := by
  obtain ⟨w,e⟩ := enumerate s.num o b X
  have bound (i) (hi : i ≤ 2*k) : zig k i < X.card := by
    unfold zig; split <;> omega
  have separate {i j : ℕ} (hi : i < X.card) (hj : j < X.card) (hne : i ≠ j) : w i ≠ w j := by
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact ne_of_apply_ne _ (e.inc _ _ hh hj).ne
    · exact (ne_of_apply_ne _ (e.inc _ _ hh hi).ne).symm
  have alt (a d b' u : ℕ) (had : a < d) (hdb : d < b') (hbu : b' < u) (hu : u < X.card) :
      ¬ Hit t (w a) (w b') (w d) (w u) :=
    s.altSafe h (e.mem _ (by omega)) (e.mem _ (by omega)) (e.mem _ (by omega)) (e.mem _ hu)
      (e.inc _ _ had (by omega)) (e.inc _ _ hdb (by omega)) (e.inc _ _ hbu hu)
  refine ⟨fun i => w (zig k i),⟨⟨?_,?_,?_⟩,by omega,?_⟩⟩
  · exact fun i hi => sub (e.mem _ (bound i hi))
  · intro i j ij hj
    apply separate (bound i (by omega)) (bound j hj)
    unfold zig
    split <;> split <;> omega
  · intro i j ij hj
    rw [zigShift s.g, s.g.switch, zigShift s.g, s.g.switch]
    apply alt <;> simp only [low,high] <;> omega
  · intro i hi
    rw [show zig k (2*k) = k by unfold zig; split <;> omega, show zig k 0 = 0 by rfl,
      s.g.flip,s.g.switch,zigShift s.g,s.g.switch]
    by_cases left : i = 0
    · subst i; exact fun hit => hit.1.2.1 rfl
    by_cases right : i+1 = 2*k
    · rw [show low i = k by unfold low; omega]
      exact fun hit => hit.1.2.2.2.1 rfl
    apply alt <;> simp only [low,high] <;> omega

theorem Sheet.twist (s : Sheet R t n o b X) (h : Mono R t n o b Z X)
    (sub : X ⊆ S) (hc : 1 ≤ c) (cap : CycleCap S t c) : X.card ≤ c+1 := by
  by_contra! bad
  let k := (X.card-1)/2
  obtain ⟨v,hv⟩ := s.turns h sub k (by unfold k; omega) (by unfold k; omega)
  have := cap v _ hv
  unfold k at this
  omega

#print axioms Sheet.twist
end TwoAnchors
