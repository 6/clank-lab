import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Version 1. Mass is one. Real time is measured in units of
the equilibrium makespan. An arc index permits parallel arcs. -/
namespace Traffic
noncomputable section
open Finset

structure Network where
  n : ℕ
  m : ℕ
  src : Fin n
  dst : Fin n
  distinct : src ≠ dst
  tail : Fin m → Fin n
  head : Fin m → Fin n
  noLoop : ∀ e, tail e ≠ head e
  noEnter : ∀ e, head e ≠ src
  noLeave : ∀ e, tail e ≠ dst
  cap : Fin m → ℝ
  delay : Fin m → ℝ
  rate : ℝ
  capPos : ∀ e, 0 < cap e
  delayNN : ∀ e, 0 ≤ delay e
  ratePos : 0 < rate

namespace Network
variable (G : Network)
abbrev V := Fin G.n
abbrev E := Fin G.m
def div (f : G.E → ℝ) (v : G.V) : ℝ :=
  ∑ e, ((if G.tail e = v then f e else 0) -
        (if G.head e = v then f e else 0))

def flux (a : ℝ) (v : G.V) : ℝ :=
  (if v = G.src then a else 0) - (if v = G.dst then a else 0)

-- A feasible strict lower bound from the static flow program in Correa, Cristi and Oosterwijk.
def Beats (H : ℝ) : Prop :=
  ∃ (F : ℝ) (f : G.E → ℝ), 0 ≤ F ∧ F ≤ G.rate ∧
    (∀ e, 0 ≤ f e ∧ f e ≤ G.cap e) ∧
    (∀ v, G.div f v = G.flux F v) ∧
    1 < H * F - ∑ e, G.delay e * f e

-- Cumulative arrivals A and exits B in physical time.
abbrev Curves := G.E → ℝ → ℝ

def Cumulative (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    0 ≤ f b - f a ∧ f b - f a ≤ L * (b-a)

-- Empty point queue, service at capacity whenever busy, then free travel.
def Service (A B : G.Curves) : Prop :=
  ∀ e, Cumulative (A e) ∧ Cumulative (B e) ∧
    (∀ t, 0 ≤ t → t ≤ G.delay e → B e t = 0) ∧
    ∀ t, 0 ≤ t →
      (∀ a, 0 ≤ a → a ≤ t → B e (t+G.delay e) ≤ A e a + G.cap e*(t-a)) ∧
      ∃ a, 0 ≤ a ∧ a ≤ t ∧ B e (t+G.delay e) = A e a + G.cap e*(t-a)

def exitAt (A B : G.Curves) (e : G.E) (t : ℝ) : ℝ :=
  t + G.delay e + (A e t - B e (t+G.delay e)) / G.cap e

-- At every physical time, one unit released by 1/rate,
-- and exactly min(t,1) delivered to the sink by t.
def Conserves (A B : G.Curves) : Prop :=
  ∀ t, 0 ≤ t → ∀ v : G.V,
    ∑ e, ((if G.tail e = v then A e t else 0) -
          (if G.head e = v then B e t else 0)) =
    (if v = G.src then min (G.rate*t) 1 else 0) -
    (if v = G.dst then min t 1 else 0)

-- Realizable route arrival times for a departure at d.
inductive Reaches (A B : G.Curves) (d : ℝ) : G.V → ℝ → Prop
  | start : Reaches A B d G.src d
  | step {e : G.E} {t : ℝ} : Reaches A B d (G.tail e) t →
      Reaches A B d (G.head e) (G.exitAt A B e t)

-- Earliest labels indexed by departing mass z. Equal cumulative
-- rank on each arc is the characterization in Correa, Cristi and Oosterwijk, section 2.2.
def Equilibrium : Prop :=
  ∃ (A B : G.Curves) (L : G.V → ℝ → ℝ),
    G.Service A B ∧ G.Conserves A B ∧
    (∀ v, ContinuousOn (L v) (Set.Icc 0 1) ∧ StrictMonoOn (L v) (Set.Icc 0 1)) ∧
    (∀ e, A e (L (G.tail e) 0) = 0) ∧
    (∀ e, ∀ t, L (G.tail e) 1 ≤ t → A e t = A e (L (G.tail e) 1)) ∧
    ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      L G.src z = z / G.rate ∧ L G.dst z = z ∧
      (∀ v, G.Reaches A B (z / G.rate) v (L v z) ∧
        ∀ t, G.Reaches A B (z / G.rate) v t → L v z ≤ t) ∧
      ∀ e, A e (L (G.tail e) z) = B e (L (G.head e) z)

end Network

def Claim : Prop := ∀ K : ℝ, 0 < K →
  ∃ (G : Network) (H : ℝ), 0 < H ∧ K * H < 1 ∧ G.Beats H ∧ G.Equilibrium

-- Profiles prescribe piecewise affine labels through the origin.
-- m phases of rank width 1/m. Idle vertices may need new labels.
abbrev Profile (m : ℕ) := Fin m → ℝ
variable {m : ℕ}

def stamp (p : Profile m) (k : ℕ) : ℝ :=
  (∑ a, if a.val < k then p a else 0) / (m : ℝ)

def compatible (p q : Profile m) (d : ℝ) (x : Profile m) : Prop :=
  ∀ i : Fin m,
    let a := stamp q i.val - stamp p i.val - d
    let b := stamp q (i.val+1) - stamp p (i.val+1) - d
    (a ≤ 0 ∧ b ≤ 0 ∧ x i = 0) ∨
    (0 ≤ a ∧ 0 ≤ b ∧ x i = q i)

-- All vertices reachable in the directed graph, with no reference
-- to queues. Unused long roads from the source can ensure this.
inductive Access (G : Network) : G.V → Prop
  | start : Access G G.src
  | step {e : G.E} : Access G (G.tail e) → Access G (G.head e)

def Phases (G : Network) (m : ℕ) : Prop :=
  0 < m ∧ (∀ v, Access G v) ∧
  ∃ (p : G.V → Profile m) (x : G.E → Profile m),
    (∀ v a, 0 < p v a) ∧
    (∀ a, p G.src a = 1/G.rate ∧ p G.dst a = 1) ∧
    (∀ e, compatible (p (G.tail e)) (p (G.head e)) (G.delay e) (x e)) ∧
    ∀ a v, G.div (fun e => G.cap e * x e a) v = G.flux 1 v

-- Ordinary internal vertices are all profiles with slopes in S.
structure Grid where
  m : ℕ
  phases : 0 < m
  S : Finset ℝ
  s : ℝ
  botMem : s ∈ S
  topMem : 1 ∈ S
  pos : 0 < s
  least : ∀ q ∈ S, s ≤ q

def Grid.has (g : Grid) (p : Profile g.m) : Prop := ∀ i, p i ∈ g.S
def flat (m : ℕ) (a : ℝ) : Profile m := fun _ => a

structure Prices (m : ℕ) where
  h : Profile m → ℝ
  price : Profile m → Profile m

def pay (Y : Prices m) (p q x : Profile m) : ℝ :=
  ∑ a, x a * (Y.price q a - Y.price p a)

def Tests (g : Grid) (Y : Prices g.m) : Prop :=
  Y.h (flat g.m g.s) ≤ g.s ∧ Y.price (flat g.m g.s) = flat g.m 0 ∧
  (∑ a, Y.price (flat g.m 1) a) ≤ 1 ∧
  ∀ (p q : Profile g.m), g.has p → g.has q → ∀ (d : ℝ), 0 ≤ d →
    (∃ k ≤ g.m, d = stamp q k - stamp p k) →
    ∀ x, compatible p q d x →
      max 0 (Y.h q - Y.h p - d) ≤ pay Y p q x

-- Each event is an increase at a single site. Serve the ties
-- at earlier sites at rate zero. Time and prices are unrestricted.
structure Event (m : ℕ) where
  p : Profile m
  q : Profile m
  site : Fin m
  w : ℝ

namespace Event
variable (e : Event m)
def served : Profile m := fun a => if e.site ≤ a then e.q a else 0
def Valid (g : Grid) (e : Event g.m) : Prop :=
  g.has e.p ∧ g.has e.q ∧ 0 ≤ e.w ∧ e.p e.site < e.q e.site ∧
  (∀ a, a ≠ e.site → e.q a = e.p a) ∧ compatible e.p e.q 0 e.served

def gain (Y : Prices m) : ℝ := e.w * (Y.h e.q - Y.h e.p)
def own (Y : Prices m) : ℝ :=
  e.w * (e.q e.site * (Y.price e.q e.site - Y.price e.p e.site))
def later (Y : Prices m) : ℝ :=
  e.w * ∑ a, if e.site < a then e.q a * (Y.price e.q a - Y.price e.p a) else 0
end Event

-- Finite weighted events are enough, since the grid is finite.
-- All three bounds have to hold on the SAME weighted events.
def Estimates : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (g : Grid) (W : List (Event g.m)),
    (∀ e ∈ W, Event.Valid g e) ∧
    ∀ Y, Tests g Y →
      Y.h (flat g.m 1) ≤ ε + (W.map (fun e => e.gain Y)).sum ∧
      (W.map (fun e => e.own Y)).sum ≤ ε ∧
      (W.map (fun e => e.later Y)).sum ≤ ε

def Alternative : Prop :=
  ∀ (g : Grid) (H : ℝ), 0 < H →
    (∃ Y, Tests g Y ∧ H ≤ Y.h (flat g.m 1)) ∨
    ∃ G : Network, G.rate = 1/g.s ∧ Phases G g.m ∧ G.Beats H

structure Inputs : Prop where
  estimates : Estimates
  duality : Alternative
  realization : ∀ (G : Network) (m : ℕ), Phases G m → G.Equilibrium

theorem event_bound {g : Grid} {Y : Prices g.m} (h : Tests g Y)
    (e : Event g.m) (he : Event.Valid g e) : e.gain Y ≤ e.own Y + e.later Y := by
  obtain ⟨hp,hq,hw,_,_,hc⟩ := he
  have hz : ∃ k ≤ g.m, (0:ℝ) = stamp e.q k - stamp e.p k :=
    ⟨0, Nat.zero_le _, by simp [stamp]⟩
  have ht := (le_max_right _ _).trans (h.2.2.2 _ _ hp hq 0 le_rfl hz e.served hc)
  rw [sub_zero] at ht
  have hs : pay Y e.p e.q e.served =
      e.q e.site * (Y.price e.q e.site - Y.price e.p e.site) +
      ∑ a, if e.site < a then e.q a * (Y.price e.q a - Y.price e.p a) else 0 := by
    let f (a : Fin g.m) := e.q a * (Y.price e.q a - Y.price e.p a)
    have hid : ∑ a, (if e.site = a then f a else 0) = f e.site := by simp
    change _ = f e.site + ∑ a, if e.site < a then f a else 0
    rw [← hid, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rcases lt_trichotomy e.site a with hl|rfl|hl
    · simp [Event.served, f, hl, hl.le, hl.ne]
    · simp [Event.served, f]
    · simp [Event.served, not_lt_of_ge hl.le, hl.not_ge, hl.ne']
  rw [hs] at ht
  unfold Event.gain Event.own Event.later
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ht hw

theorem sum_bound {g : Grid} {Y : Prices g.m} (h : Tests g Y)
    (W : List (Event g.m)) (hw : ∀ e ∈ W, Event.Valid g e) :
    (W.map (fun e => e.gain Y)).sum ≤
      (W.map (fun e => e.own Y)).sum + (W.map (fun e => e.later Y)).sum := by
  induction W with
  | nil => simp
  | cons e W ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := event_bound h e (hw e (List.mem_cons_self ..))
    have hb := ih (fun b hmem => hw b (List.mem_cons_of_mem _ hmem))
    linarith

theorem main_of_inputs : Inputs → Claim := by
  intro data K hK
  let H := 1 / (2*K)
  have hH : 0 < H := by unfold H; positivity
  have hKH : K * H < 1 := by
    unfold H
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨g,W,hw,hb⟩ := data.estimates (H/4) (by positivity)
  rcases data.duality g H hH with ⟨Y,hy,ht⟩ | ⟨G,_,hp,ho⟩
  · obtain ⟨a,b,c⟩ := hb Y hy
    have := sum_bound hy W hw
    linarith
  · exact ⟨G,H,hH,hKH,ho,data.realization G g.m hp⟩

end
end Traffic
#print axioms Traffic.event_bound
#print axioms Traffic.sum_bound
#print axioms Traffic.main_of_inputs
