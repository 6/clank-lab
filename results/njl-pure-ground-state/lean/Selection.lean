import Std

/-!
Selection and rotation of four real spatial means.  The laws, their
measure-theoretic properties and the physical inputs are explicit parameters.
There are no assumptions about invariance of the individual pure states.
-/
namespace NJL

open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedRing R] {S K : Type}

inductive Channel where
  | sOne | sTwo | pOne | pTwo
open Channel

def Lim (u : Nat → R) (x : R) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n ≥ N, x - ε < u n ∧ u n < x + ε

def Converges {T : Type} (u : Nat → T → R) (t : T) : Prop :=
  ∃ x, Lim (fun n => u n t) x

/-- In the application, full means almost everywhere, avg means integral,
good means bounded and measurable, and test means a uniformly bounded
sequence of measurable functions. -/
structure Law (T R : Type) [Field R] [LE R] [LT R] where
  full : (T → Prop) → Prop
  avg : (T → R) → R
  good : (T → R) → Prop
  test : (Nat → T → R) → Prop
  mono : ∀ {P Q}, full P → (∀ t, P t → Q t) → full Q
  inter : ∀ {P Q}, full P → full Q → full (fun t => P t ∧ Q t)
  dct : ∀ u, test u → full (Converges u) →
    ∃ f, good f ∧ full (fun t => Lim (fun n => u n t) (f t)) ∧
      Lim (fun n => avg (u n)) (avg f)
  nonpos : ∀ f, good f → full (fun t => f t ≤ 0) → avg f ≤ 0

structure Means (R : Type) where
  a : R
  b : R
  c : R
  d : R

def axial (k : R) (v : Means R) : Means R :=
  ⟨k*(v.a+v.c), k*(v.b+v.d), k*(v.c-v.a), k*(v.d-v.b)⟩
def plus (k : R) (v : Means R) : Means R :=
  ⟨k*(v.a+v.b), k*(v.b-v.a), k*(v.c+v.d), k*(v.d-v.c)⟩
def minus (k : R) (v : Means R) : Means R :=
  ⟨k*(v.a-v.b), k*(v.b+v.a), k*(v.c-v.d), k*(v.d+v.c)⟩
def turn (v : Means R) : Means R := ⟨v.a, -v.b, v.c, -v.d⟩

abbrev LocalMeans (S R : Type) := Channel → Nat → S → R

def Realizes (pureGround : S → Prop) (m : LocalMeans S R) (v : Means R) : Prop :=
  ∃ s, pureGround s ∧ Lim (fun n => m sOne n s) v.a ∧ Lim (fun n => m sTwo n s) v.b ∧
    Lim (fun n => m pOne n s) v.c ∧ Lim (fun n => m pTwo n s) v.d

def Claim (pureGround : S → Prop) (m : LocalMeans S R) : Prop :=
  ∃ s, pureGround s ∧ ∃ x y, 0 < x ∧ 0 < y ∧
    Lim (fun n => m sOne n s) x ∧ Lim (fun n => m pTwo n s) y

structure Symmetries (realized : Means R → Prop) (k : R) : Prop where
  pos : 0 < k
  ax : ∀ v, realized v → realized (axial k v)
  pl : ∀ v, realized v → realized (plus k v)
  mi : ∀ v, realized v → realized (minus k v)
  tr : ∀ v, realized v → realized (turn v)

theorem orbit {realized : Means R → Prop} {k : R} (sym : Symmetries realized k)
    (v : Means R) (hv : realized v) (ha : 0 < v.a) :
    ∃ w, realized w ∧ 0 < w.a ∧ 0 < w.d := by
  have kp := sym.pos
  have first : ∃ x, realized x ∧ 0 < x.a ∧ x.c ≠ 0 := by
    by_cases hc : v.c = 0
    · refine ⟨axial k v, sym.ax v hv, OrderedRing.mul_pos kp (by grind), ?_⟩
      have h : k * (v.c - v.a) < 0 := by
        have h' := OrderedRing.mul_pos kp (show 0 < v.a - v.c by grind)
        grind
      exact ne_of_lt h
    · exact ⟨v, hv, ha, hc⟩
  obtain ⟨x, hx, xa, xc⟩ := first
  have second : ∃ y, realized y ∧ 0 < y.a ∧ y.d ≠ 0 := by
    by_cases hd : x.d = 0
    · have h : 0 < x.a + x.b ∨ 0 < x.a - x.b := by grind
      rcases h with h|h
      · refine ⟨plus k x, sym.pl x hx, OrderedRing.mul_pos kp h, ?_⟩
        change k * (x.d - x.c) ≠ 0
        grind
      · refine ⟨minus k x, sym.mi x hx, OrderedRing.mul_pos kp h, ?_⟩
        change k * (x.d + x.c) ≠ 0
        grind
    · exact ⟨x, hx, xa, hd⟩
  obtain ⟨y, hy, ya, yd⟩ := second
  by_cases hd : 0 < y.d
  · exact ⟨y, hy, ya, hd⟩
  · exact ⟨turn y, sym.tr y hy, ya, show 0 < -y.d by grind⟩

/-- μ is the pure-state decomposition, ν and cond are the unconditional
and conditional spectral laws, u the classical averages.  The condition
mix is the null-set property of a mixture for Borel events. -/
structure Inputs (pureGround : S → Prop) (m : LocalMeans S R)
    (μ : Law S R) (ν : Channel → Law K R) (cond : Channel → S → Law K R)
    (u : Channel → Nat → K → R) (borel : (K → Prop) → Prop) (p k : R) : Prop where
  pure : μ.full pureGround
  first : ∀ n, μ.avg (m sOne n) = p
  pos : 0 < p
  outer : μ.test (m sOne)
  spectral : ∀ i s n, m i n s = (cond i s).avg (u i n)
  inner : ∀ i s, (cond i s).test (u i)
  mix : ∀ i E, borel E → (ν i).full E → μ.full (fun s => (cond i s).full E)
  measurable : ∀ i, borel (Converges (u i))
  ergodicTheorem : ∀ i, (ν i).full (Converges (u i))
  symmetry : Symmetries (Realizes pureGround m) k

theorem main_of_inputs {pureGround : S → Prop} {m : LocalMeans S R}
    {μ : Law S R} {ν : Channel → Law K R} {cond : Channel → S → Law K R}
    {u : Channel → Nat → K → R} {borel : (K → Prop) → Prop} {p k : R}
    (h : Inputs pureGround m μ ν cond u borel p k) : Claim pureGround m := by
  have conv (i : Channel) : μ.full (Converges (m i)) := by
    apply μ.mono (h.mix i _ (h.measurable i) (h.ergodicTheorem i))
    intro s hs
    obtain ⟨f, _, _, hf⟩ := (cond i s).dct _ (h.inner i s) hs
    exact ⟨_, by simpa only [h.spectral] using hf⟩
  obtain ⟨f, good, value, limit⟩ := μ.dct _ h.outer (conv sOne)
  have positive : 0 < μ.avg f := by
    obtain ⟨N, hN⟩ := limit p h.pos
    have bound := (hN N (Nat.le_refl N)).2
    simp only [h.first] at bound
    grind
  let P := fun s => pureGround s ∧ Lim (fun n => m sOne n s) (f s) ∧
    Converges (m sTwo) s ∧ Converges (m pOne) s ∧ Converges (m pTwo) s
  have full : μ.full P :=
    μ.inter h.pure (μ.inter value (μ.inter (conv sTwo) (μ.inter (conv pOne) (conv pTwo))))
  have exists_pos : ∃ s, P s ∧ 0 < f s := by
    apply Classical.byContradiction
    intro hn
    have non := μ.nonpos f good (μ.mono full (by
      intro s hs
      have h' : ¬ 0 < f s := fun hfs => hn ⟨s, hs, hfs⟩
      grind))
    grind
  obtain ⟨s, ⟨hp, ha, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩, hpos⟩ := exists_pos
  have hr : Realizes pureGround m ⟨f s, b, c, d⟩ := ⟨s, hp, ha, hb, hc, hd⟩
  obtain ⟨w, ⟨t, ht, ht1, _, _, ht2⟩, hw1, hw2⟩ := orbit h.symmetry _ hr hpos
  exact ⟨t, ht, w.a, w.d, hw1, hw2, ht1, ht2⟩

#print axioms orbit
#print axioms main_of_inputs
end NJL
