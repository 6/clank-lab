import Eternal

/-!
Theorem 1, in cumulative form. For equilibrium rates see Rates.lean.
For the coordinated schedule and ratio see Repetition.lean and Ratio.lean.

Network (Reduction.lean) has n vertices and m indexed arcs (Fin n and Fin m).
The source and sink are distinct. There are no loops, arcs entering the source
or arcs leaving the sink. Each capacity and the source rate are positive.
Delays are nonnegative. No restriction is placed on sums around cycles.
-/
namespace Routing
open Traffic Set
noncomputable section

variable (G : Network)
-- H is a strict upper bound on the coordinated time for the first unit.
def benchmark (H : ℝ) : Prop :=
  ∃ (F : ℝ) (f : Fin G.m → ℝ), 0 ≤ F ∧ F ≤ G.rate ∧
    (∀ e, 0 ≤ f e ∧ f e ≤ G.cap e) ∧
    (∀ v, (∑ e, ((if G.tail e = v then f e else 0) -
                 (if G.head e = v then f e else 0))) =
          (if v = G.src then F else 0) - (if v = G.dst then F else 0)) ∧
    1 < H * F - ∑ e, G.delay e * f e

def cumulative (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    0 ≤ f b - f a ∧ f b - f a ≤ C * (b - a)

def queues (A B : Fin G.m → ℝ → ℝ) : Prop :=
  ∀ e, cumulative (A e) ∧ cumulative (B e) ∧
    (∀ t, 0 ≤ t → t ≤ G.delay e → B e t = 0) ∧
    ∀ t, 0 ≤ t →
      (∀ a, 0 ≤ a → a ≤ t → B e (t + G.delay e) ≤ A e a + G.cap e * (t - a)) ∧
      ∃ a, 0 ≤ a ∧ a ≤ t ∧ B e (t + G.delay e) = A e a + G.cap e * (t - a)

def exitTime (A B : Fin G.m → ℝ → ℝ) (e : Fin G.m) (t : ℝ) : ℝ :=
  t + G.delay e + (A e t - B e (t + G.delay e)) / G.cap e

-- G.Reaches A B d is the least relation containing (G.src, d)
-- and closed under (G.tail e, t) ↦ (G.head e, exitTime G A B e t).
-- The two constructors start and step in Reduction.lean give exactly these rules.
def continuingOn (A B : Fin G.m → ℝ → ℝ) (L : Fin G.n → ℝ → ℝ) : Prop :=
    queues G A B ∧
    (∀ t, 0 ≤ t → ∀ v, v ≠ G.dst →
      ∑ e, ((if G.tail e = v then A e t else 0) -
            (if G.head e = v then B e t else 0)) =
        (if v = G.src then G.rate * t else 0)) ∧
    (∀ t, 0 ≤ t → t ≤ 1 → (∑ e, if G.head e = G.dst then B e t else 0) = t) ∧
    (∀ v, ContinuousOn (L v) (Ici 0) ∧ MonotoneOn (L v) (Ici 0)) ∧
    ∀ z : ℝ, 0 ≤ z →
      L G.src z = z / G.rate ∧ (z ≤ 1 → L G.dst z = z) ∧
      (∀ v, G.Reaches A B (z / G.rate) v (L v z) ∧
        ∀ t, G.Reaches A B (z / G.rate) v t → L v z ≤ t) ∧
      ∀ e, A e (L (G.tail e) z) = B e (L (G.head e) z) ∧
        (L (G.head e) z < exitTime G A B e (L (G.tail e) z) →
          ∃ r, r < L (G.tail e) z ∧
            ∀ s, r ≤ s → s ≤ L (G.tail e) z → A e s = A e (L (G.tail e) z))

def continuing : Prop := ∃ A B L, continuingOn G A B L

theorem unbounded (K : ℝ) (hK : 0 < K) :
    ∃ (G : Network) (H : ℝ), 0 < H ∧ K * H < 1 ∧ benchmark G H ∧ continuing G :=
  Traffic.eternal K hK

-- Compare with the proof predicates even in the reverse direction.
example (H : ℝ) : benchmark G H ↔ G.Beats H := Iff.rfl
example : continuing G ↔ G.Persistent := Iff.rfl
example (A B : G.Curves) (d t : ℝ) (e : G.E) (h : G.Reaches A B d (G.tail e) t) :
    G.Reaches A B d (G.head e) (exitTime G A B e t) :=
  .step (e := e) h
example (e : G.E) (t : ℝ) :
    exitTime G (fun _ _ => 0) (fun _ _ => 0) e t = t + G.delay e := by
  simp [exitTime]

/-- info: 'Routing.unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Routing.unbounded

end
end Routing
