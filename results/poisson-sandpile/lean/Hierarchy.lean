import Closure

/-!
Composition of the two block implications, including the return to deferred
boxes. Local sweep witnesses refer only to geometry, ranks and site heights.
They cannot assume the conclusion about the least closure.
-/
namespace Sandpile.Hierarchy
open Sandpile.Delay Classical

structure Grid (V I : Type) where
  axes : List I
  nbr : V → I → Bool → V
  parent : Nat → V → V
  deferBlock : Nat → V → Prop
  incident : Nat → Nat → V → I → Prop

variable {V I : Type} (G : Grid V I)

def row (x : V) (i : I) := [G.nbr x i false, G.nbr x i true]
def nb (x : V) := G.axes.flatMap (row G x)
def supplies (F : V → Prop) (x : V) (i : I) :=
  F (G.nbr x i false) ∨ F (G.nbr x i true)

def Meets (j p a : Nat) (x : V) (F : V → Prop) : Prop :=
  (a : Int) ≤ total (bit (supplies G F x)) G.axes ∧
  ∀ i, G.incident j p x i → ∀ s, F (G.nbr x i s)

def retained (U : V → Prop) : Nat → V → Prop
  | 0, x => U x
  | j+1, x => ∀ y, G.parent j y = x → ¬G.deferBlock j y → retained U j y

theorem retained_mono {U W : V → Prop} (le : ∀ x, U x → W x)
    (j : Nat) (x : V) (h : retained G U j x) : retained G W j x := by
  induction j generalizing x with
  | zero => exact le x h
  | succ j ih =>
    rw [retained] at h ⊢
    exact fun y hy he => ih y (h y hy he)

theorem meets_mono {F W : V → Prop} (le : ∀ y, F y → W y)
    {j p a : Nat} {x : V} (h : Meets G j p a x F) : Meets G j p a x W := by
  refine ⟨Int.le_trans h.1 (total_mono _ ?_), fun i hi s => le _ (h.2 i hi s)⟩
  intro i _
  exact bit_mono _ _ _ (fun h => Or.imp (le _) (le _) h)

private theorem payment (x : V) (U : V → Prop) (P : I → Prop)
    (double : ∀ i, P i → ∀ s, U (G.nbr x i s)) (L : List I) :
    total (bit (supplies G U x)) L + total (bit P) L ≤
      total (bit U) (L.flatMap (row G x)) := by
  induction L with
  | nil => simp [total]
  | cons i L ih =>
    have one : bit (supplies G U x) i + bit P i ≤
        bit U (G.nbr x i false) + bit U (G.nbr x i true) := by
      by_cases hi : P i
      · simp [bit, supplies, hi, double i hi]
      · by_cases ha : U (G.nbr x i false) <;> by_cases hb : U (G.nbr x i true) <;>
          simp [bit, supplies, hi, ha, hb]
    simp only [total, List.flatMap_cons, row, List.cons_append, List.nil_append,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem nonneg (U : V → Prop) (L : List V) : 0 ≤ total (bit U) L := by
  induction L with
  | nil => simp [total]
  | cons x L ih =>
    have h : 0 ≤ bit U x := by unfold bit; split <;> omega
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem ranked (rank : V → Nat) (P : V → Prop)
    (step : ∀ x, (∀ y, rank y < rank x → P y) → P x) : ∀ x, P x := by
  suffices h : ∀ n, ∀ x, rank x = n → P x from fun x => h _ x rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx
    exact step x (fun y hy => ih (rank y) (by omega) y rfl)

variable (η : V → Int) (r : Nat)

def demand (r δ j : Nat) := if δ = 0 then r-j else r+2

def lower (p δ : Nat) (x : V) : Prop :=
  (nb G x).length ≤ η x + (↑(r+δ) : Int) + total (bit (G.incident 0 p x)) G.axes

def seed (x : V) : Prop := (nb G x).length ≤ η x

structure Witness : Prop where
  bottom : ∀ x, ¬G.deferBlock 0 x
  topBound : ∀ x, retained G (lower G η r r 0) r x
  topOrder : ∃ rank : V → Nat, ∀ x, Meets G r r 0 x (fun y => rank y < rank x)
  sweep : ∀ j, j < r → ∀ p, j+1 ≤ p → ∀ δ, δ = 0 ∨ δ = 2 → ∀ x F,
    Meets G (j+1) p (demand r δ (j+1)) x F →
    ∃ rank : V → Nat, ∀ y, G.parent j y = x → ¬G.deferBlock j y →
      retained G (seed G η) j y ∨
      Meets G j p (demand r δ j) y (fun z => ¬G.deferBlock j z ∧
        (F (G.parent j z) ∨ (G.parent j z = x ∧ rank z < rank y)))
  returnBound : ∀ j, j < r → 0 < j → ∀ x, retained G (lower G η r (j+1) 2) j x
  returnOrder : ∀ j, j < r → 0 < j → ∃ rank : V → Nat, ∀ x, G.deferBlock j x →
    Meets G j (j+1) (r+2) x (fun y => ¬G.deferBlock j y ∨ rank y < rank x)

variable {G η r} (w : Witness G η r) {U : V → Prop} (cl : Closed (nb G) η U)
include w cl

theorem block (j : Nat) (hj : j ≤ r) (p : Nat) (hp : j ≤ p)
    (δ : Nat) (hd : δ = 0 ∨ δ = 2) (x : V)
    (hx : retained G (lower G η r p δ) j x)
    (hm : Meets G j p (demand r δ j) x (retained G U j)) :
    retained G U j x := by
  induction j generalizing x with
  | zero =>
    rw [retained] at hx ⊢
    unfold lower at hx
    simp only [retained] at hm
    have pay := payment G x U _ hm.2 G.axes
    have axes := hm.1
    have eq : demand r δ 0 = r+δ := by rcases hd with rfl|rfl <;> simp [demand]
    rw [eq] at axes
    change (↑(r+δ) : Int) ≤ total (bit (supplies G U x)) G.axes at axes
    apply cl
    unfold nb at *
    omega
  | succ j ih =>
    obtain ⟨rank, spec⟩ := w.sweep j hj p hp δ hd x _ hm
    rw [retained] at hx ⊢
    apply ranked rank
    intro y prev hy he
    rcases spec y hy he with hs|hs
    · apply retained_mono G _ j y hs
      intro z hz
      apply cl
      unfold seed at hz
      have := nonneg U (nb G z)
      omega
    · apply ih (by omega) (by omega) y (hx y hy he)
      refine meets_mono G ?_ hs
      rintro z ⟨hn, hold|⟨hz,lt⟩⟩
      · rw [retained] at hold
        exact hold z rfl hn
      · exact prev z lt hz hn

theorem full : ∀ x, U x := by
  have top : ∀ x, retained G U r x := by
    obtain ⟨rank, spec⟩ := w.topOrder
    apply ranked rank
    intro x prev
    apply block w cl r (by omega) r (by omega) 0 (.inl rfl) x (w.topBound x)
    simpa only [demand, ↓reduceIte, Nat.sub_self] using meets_mono G prev (spec x)
  have descend (j : Nat) (hj : j < r) (above : ∀ x, retained G U (j+1) x) :
      ∀ x, retained G U j x := by
    have outside (y : V) (he : ¬G.deferBlock j y) : retained G U j y := by
      have par := above (G.parent j y)
      rw [retained] at par
      exact par y rfl he
    by_cases h : j = 0
    · subst j
      exact fun x => outside x (w.bottom x)
    obtain ⟨rank, spec⟩ := w.returnOrder j hj (by omega)
    apply ranked rank
    intro x prev
    by_cases hx : G.deferBlock j x
    · apply block w cl j (by omega) (j+1) (by omega) 2 (.inr rfl) x
        (w.returnBound j hj (by omega) x)
      exact meets_mono G (fun y hy => hy.elim (outside y) (prev y)) (spec x hx)
    · exact outside x hx
  have down (k : Nat) : ∀ x, retained G U (r-k) x := by
    induction k with
    | zero => exact top
    | succ k ih =>
      by_cases hk : k < r
      · apply descend _ (by omega)
        rwa [show r-(k+1)+1 = r-k by omega]
      · rwa [show r-(k+1) = r-k by omega]
  simpa only [Nat.sub_self, retained] using down r

omit w cl in
theorem sustained (G : Grid V I) (A h : V → Nat) (r : Nat)
    (cert : Witness G (fun x => (A x : Int) - lap (nb G) h x) r)
    (x : V) (k : Nat) : ∃ t, k ≤ count (nb G) A t x :=
  full_closure_infinite (nb G) A h (fun _ closed => full cert closed) x k

#print axioms sustained
end Sandpile.Hierarchy
