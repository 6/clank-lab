import Unbounded

/-! Continue a finite equilibrium beyond the measured unit of demand.
No positivity condition on the sum of delays around a cycle. -/
namespace Traffic
noncomputable section
open Set

namespace Network
variable (G : Network)

def Persistent : Prop :=
  ∃ (A B : G.Curves) (L : G.V → ℝ → ℝ),
    G.Service A B ∧
    (∀ t, 0 ≤ t → ∀ v : G.V, v ≠ G.dst →
      ∑ e, ((if G.tail e = v then A e t else 0) -
            (if G.head e = v then B e t else 0)) =
        (if v = G.src then G.rate*t else 0)) ∧
    (∀ t, 0 ≤ t → t ≤ 1 →
      (∑ e, if G.head e = G.dst then B e t else 0) = t) ∧
    (∀ v, ContinuousOn (L v) (Ici 0) ∧ MonotoneOn (L v) (Ici 0)) ∧
    ∀ z : ℝ, 0 ≤ z →
      L G.src z = z / G.rate ∧ (z ≤ 1 → L G.dst z = z) ∧
      (∀ v, G.Reaches A B (z / G.rate) v (L v z) ∧
        ∀ t, G.Reaches A B (z / G.rate) v t → L v z ≤ t) ∧
      ∀ e, A e (L (G.tail e) z) = B e (L (G.head e) z) ∧
        (L (G.head e) z < G.exitAt A B e (L (G.tail e) z) →
          ∃ r, r < L (G.tail e) z ∧
            ∀ s, r ≤ s → s ≤ L (G.tail e) z → A e s = A e (L (G.tail e) z))

end Network

def InfiniteClaim : Prop := ∀ K : ℝ, 0 < K →
  ∃ (G : Network) (H : ℝ), 0 < H ∧ K * H < 1 ∧ G.Beats H ∧ G.Persistent

namespace Forever
variable {G : Network}

inductive Via (G : Network) (P : G.E → Prop) : G.V → Prop
  | start : Via G P G.src
  | step {e : G.E} : Via G P (G.tail e) → P e → Via G P (G.head e)

structure Point (G : Network) where
  L : G.V → ℝ
  X : G.E → ℝ

def Active (G : Network) (l : G.V → ℝ) (e : G.E) : Prop :=
  l (G.tail e) + G.delay e ≤ l (G.head e)

structure Valid (p : Point G) (z : ℝ) : Prop where
  src : p.L G.src = z / G.rate
  div : ∀ v, G.div p.X v = G.flux z v
  via : ∀ v, Via G (Active G p.L) v

structure Bounds (c d x y x' y' f : ℝ) : Prop where
  nn : 0 ≤ f
  hi : f ≤ c * max 0 (y' - max y (x+d))
  lo : c * (y' - max y (x'+d)) ≤ f

structure Pair (p q : Point G) : Prop where
  mono : ∀ v, p.L v ≤ q.L v
  bound : ∀ e, Bounds (G.cap e) (G.delay e)
    (p.L (G.tail e)) (p.L (G.head e)) (q.L (G.tail e)) (q.L (G.head e))
    (q.X e - p.X e)

structure Piece (p : ℝ → Point G) (I : Set ℝ) : Prop where
  valid : ∀ z ∈ I, Valid (p z) z
  pair : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → Pair (p a) (p b)
  cont : ∀ v, ContinuousOn (fun z => (p z).L v) I

structure Initial (p : ℝ → Point G) : Prop where
  first : Piece p (Icc 0 1)
  dst : ∀ z ∈ Icc (0 : ℝ) 1, (p z).L G.dst = z
  zero : ∀ e, (p 0).X e = 0
  free : ∀ e, (p 0).L (G.head e) ≤ (p 0).L (G.tail e) + G.delay e

structure Inputs : Prop where
  initialRanks : ∀ G : Network, G.Equilibrium → ∃ p : ℝ → Point G, Initial p
  future : ∀ (G : Network) (a : Point G), Valid a 1 →
    ∃ q : ℝ → Point G, q 1 = a ∧ Piece q (Ici 1)
  join : ∀ (G : Network) (p q : ℝ → Point G),
    Initial p → q 1 = p 1 → Piece q (Ici 1) →
    ∃ r : ℝ → Point G, Initial r ∧ Piece r (Ici 0)
  realize : ∀ (G : Network) (r : ℝ → Point G),
    Initial r → Piece r (Ici 0) → G.Persistent

theorem main_of_inputs (h : Inputs) : InfiniteClaim := by
  intro K hK
  obtain ⟨G, H, hH, hKH, hB, he⟩ := unbounded K hK
  obtain ⟨p, hp⟩ := h.initialRanks G he
  obtain ⟨q, eq, hq⟩ := h.future G (p 1) (hp.first.valid 1 ⟨zero_le_one, le_rfl⟩)
  obtain ⟨r, hi, hr⟩ := h.join G p q hp eq hq
  exact ⟨G, H, hH, hKH, hB, h.realize G r hi hr⟩

end Forever
end
end Traffic

#print axioms Traffic.Forever.main_of_inputs
