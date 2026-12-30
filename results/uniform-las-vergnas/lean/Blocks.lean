import Core
namespace LV
local instance : Std.Commutative (fun x y : Bool => x ^^ y) := ⟨Bool.xor_comm⟩
variable {n : Nat} {A : Board n} (w : Weight)

def ll (i j : Nat) := w (i-1) j ^^ w (i+1) j
def rr (i j : Nat) := w i (j-1) ^^ w i (j+1)
def lr (i j : Nat) := w i j ^^ w (i-1) (j+1) ^^ w (i-1) j ^^ w i (j+1)
def rl (i j : Nat) := true ^^ w i j ^^ w (i+1) (j-1) ^^ w (i+1) j ^^ w i (j-1)

theorem dropSize (h : Regular A) {s x} (hx : A.has s x) :
    A.size (A.del s x) = A.size s - 1 := by
  have := h.inward _ _ hx
  omega

theorem dup (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl

theorem leftBlock (h : Regular A) (u v : A.S) (x y : A.E)
    (hx : A.has u x) (hy : ¬ A.has u y) :
    D (join A w) (u,v) (.inl x) (.inl y) =
      (ll w (A.size u) (A.size v) ^^ D A u x y) := by
  simp only [D, raw, join, ll, dropSize h hx, h.outward u y hy, h.swap u x y hx hy]
  ac_nf
  simp only [dup]

theorem rightBlock (h : Regular A) (u v : A.S) (x y : A.E)
    (hx : A.has v x) (hy : ¬ A.has v y) :
    D (join A w) (u,v) (.inr x) (.inr y) =
      (rr w (A.size u) (A.size v) ^^ D A v x y) := by
  simp only [D, raw, join, rr, dropSize h hx, h.outward v y hy, h.swap v x y hx hy]
  ac_nf
  simp only [dup]

theorem lrBlock (h : Regular A) (u v : A.S) (x y : A.E)
    (hx : A.has u x) (hy : ¬ A.has v y) :
    D (join A w) (u,v) (.inl x) (.inr y) = lr w (A.size u) (A.size v) := by
  simp only [D, raw, join, lr, dropSize h hx, h.outward v y hy, Bool.false_xor]
  ac_nf
  simp only [Bool.xor_self, Bool.xor_false]

theorem rlBlock (h : Regular A) (u v : A.S) (x y : A.E)
    (hx : A.has v x) (hy : ¬ A.has u y) :
    D (join A w) (u,v) (.inr x) (.inl y) = rl w (A.size u) (A.size v) := by
  simp only [D, raw, join, rl, dropSize h hx, h.outward u y hy]
  ac_nf
  simp only [Bool.xor_self, Bool.xor_false]

def Step (m : Nat) (p q : Bound) : Prop :=
  ∀ i j d, i ≤ m → j ≤ m →
    p i (ll w i j ^^ d) → p j (rr w i j ^^ d) →
    (0 < i → j < m → lr w i j = d) →
    (0 < j → i < m → rl w i j = d) → q (i+j) d

theorem move {a b c : Bool} (e : (a ^^ b) = c) : b = (a ^^ c) := by
  rw [← e, dup]

theorem coverStep {p q : Bound} (h : Flag A) (cp : Covers A p)
    (step : Step w n p q) : Covers (join A w) q := by
  rintro ⟨u,v⟩ d flat
  apply step (A.size u) (A.size v) d (h.bound u) (h.bound v)
  · apply cp
    intro x y hx hy
    apply move
    rw [← leftBlock w h.toRegular u v x y hx hy]
    exact flat (.inl x) (.inl y) hx hy
  · apply cp
    intro x y hx hy
    apply move
    rw [← rightBlock w h.toRegular u v x y hx hy]
    exact flat (.inr x) (.inr y) hx hy
  · intro hi hj
    obtain ⟨x,hx⟩ := h.inside u hi
    obtain ⟨y,hy⟩ := h.outside v hj
    rw [← lrBlock w h.toRegular u v x y hx hy]
    exact flat (.inl x) (.inr y) hx hy
  · intro hj hi
    obtain ⟨x,hx⟩ := h.inside v hj
    obtain ⟨y,hy⟩ := h.outside u hi
    rw [← rlBlock w h.toRegular u v x y hx hy]
    exact flat (.inr x) (.inl y) hx hy

def EndTest : Prop :=
  ∀ i j, i+j = 5 →
  middle i (ll w i j ^^ lr w i j) → middle j (rr w i j ^^ rl w i j) → False

theorem endStep (test : EndTest w) {B : Board 24} (h : Flag B)
    (cm : Covers B middle) :
    ∀ s, (join B w).size s = 5 → ¬ Rows (join B w) s := by
  rintro ⟨u,v⟩ eq rows
  change B.size u + B.size v = 5 at eq
  apply test _ _ eq
  · obtain ⟨z,hz⟩ := h.outside v (by omega)
    apply cm
    intro x y hx hy
    apply move
    rw [← leftBlock w h.toRegular u v x y hx hy,
        ← lrBlock w h.toRegular u v x z hx hz]
    exact rows (.inl x) (.inl y) (.inr z) hx hy hz
  · obtain ⟨z,hz⟩ := h.outside u (by omega)
    apply cm
    intro x y hx hy
    apply move
    rw [← rightBlock w h.toRegular u v x y hx hy,
        ← rlBlock w h.toRegular u v x z hx hz]
    exact rows (.inr x) (.inr y) (.inl z) hx hy hz
end LV
