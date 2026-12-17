import Std
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
namespace Cage
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  simple : ∀ i, adj i i = false
  symm : ∀ i j, adj i j = adj j i
  cubic : ∀ i, ((List.finRange n).filter (adj i)).length = 3
  girth : ∀ (p : List (Fin n)) (a b : Fin n), p.Nodup → p.head? = some a →
    p.getLast? = some b → (∀ ij ∈ p.zip p.tail, adj ij.1 ij.2 = true) →
    adj b a = true → 3 ≤ p.length → 7 ≤ p.length

def powers {V : Type} : List V → List (List V)
  | [] => [[]]
  | i :: l => let t := powers l; t ++ t.map (i :: ·)

def sizes {n} (G : Graph n) : List Nat :=
  ((powers (List.finRange n)).filter (fun s =>
    s.all fun i => s.all fun j => !(G.adj i j))).map List.length

def tc : List Nat := [1,30,390,2890,13515,41736,86610,120690,111225,66090,
  24948,6420,1370,240,30,2]

def gap {n} (G : Graph n) (x : K) : K :=
  let z := ((sizes G).map (fun k => x^k)).sum
  let m := ((sizes G).map (fun (k : Nat) => (k : K)*x^k)).sum
  let t := (tc.zipIdx.map (fun (c,k) => (c : K)*x^k)).sum
  let u := (tc.zipIdx.map (fun (c,k) => (k : K)*(c : K)*x^k)).sum
  (n : K)*z*u - 30*t*m

def Claim (K : Type) [Field K] [LE K] [LT K] : Prop :=
  ∀ {n : Nat}, 0 < n → ∀ G : Graph n, ∀ x : K, 0 < x → x ≤ 1 → 0 ≤ gap G x

-- One ordinary term is a pair (exterior weight, local slack).
-- Distinguished contacts are removed from ordinary and grouped by multiplicity.
structure Row (K : Type) where
  ordinary : List (K × K)
  noneW : K
  oneW : K
  twoW : K
  a : K
  b : K
  charge11 : K
  charge22 : K

structure Table (K : Type) where
  rows : List (Row K)
  scale : K
  -- cost = three times the debit on 22, p and q are the relative
  -- weights guaranteed per distinguished single and double.
  cost : K
  p : K
  q : K
  r1 : K
  r2 : K

def basic (r : Row K) := (r.ordinary.map fun (w,h) => w*h).sum

def total (t : Table K) (r : Row K) :=
  basic r + r.oneW*t.r1 + r.twoW*t.r2 - r.noneW*t.cost -
  r.charge11 + r.charge22

structure Inputs (K : Type) [Field K] [LE K] [LT K] where
  data : ∀ {n}, Graph n → K → Table K
  scaled : ∀ {n}, 0 < n → ∀ (G : Graph n) (x : K), 0 < x → x ≤ 1 →
    0 < (data G x).scale
  transport : ∀ {n}, 0 < n → ∀ (G : Graph n) (x : K), 0 < x → x ≤ 1 →
    let t := data G x
    (t.rows.map (total t)).sum = t.scale * gap G x
  localSigns : ∀ {n} (G : Graph n) (x : K), 0 < x → x ≤ 1 →
    let t := data G x
    0 ≤ t.r1 ∧ 0 ≤ t.r2 ∧
    (t.cost ≤ 3*t.p*t.r1 ∧ t.cost ≤ t.p*t.r1 + t.q*t.r2 ∧ t.cost ≤ 2*t.q*t.r2) ∧
    ∀ r ∈ t.rows, ∀ wh ∈ r.ordinary, 0 ≤ wh.2
  weights : ∀ {n} (G : Graph n) (x : K), 0 < x → x ≤ 1 →
    let t := data G x
    ∀ r ∈ t.rows, (∀ wh ∈ r.ordinary, 0 ≤ wh.1) ∧ 0 ≤ r.noneW ∧
      r.noneW*(r.a*t.p) ≤ r.oneW ∧ r.noneW*(r.b*t.q) ≤ r.twoW
  contacts : ∀ {n} (G : Graph n) (x : K), 0 < x → x ≤ 1 →
    ∀ r ∈ (data G x).rows, (r.a = 3 ∧ r.b = 0) ∨
      (r.a = 1 ∧ r.b = 1) ∨ (r.a = 0 ∧ r.b = 2)
  erasure : ∀ {n} (G : Graph n) (x : K), 0 < x → x ≤ 1 →
    ∀ r ∈ (data G x).rows, r.charge11 ≤ r.charge22

theorem nonneg_map {V : Type} (f : V → K) (l : List V) (h : ∀ v ∈ l, 0 ≤ f v) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hb := ih (fun v hv => h v (by simp [hv]))
    rw [List.map_cons, List.sum_cons]
    grind

theorem main_of_inputs (I : Inputs K) : Claim K := by
  intro n hn G x hx h1
  let t := I.data G x
  have pos : 0 < t.scale := I.scaled hn G x hx h1
  suffices h : 0 ≤ t.scale * gap G x by
    by_cases hg : 0 ≤ gap G x
    · exact hg
    have neg : gap G x < 0 := by grind
    have := OrderedRing.mul_neg_of_pos_of_neg pos neg
    grind
  rw [← show (t.rows.map (total t)).sum = t.scale * gap G x from
    I.transport hn G x hx h1]
  apply nonneg_map
  intro r hr
  obtain ⟨h1r,h2r,⟨s,m,d⟩,hs⟩ := I.localSigns G x hx h1
  obtain ⟨hw,hnw,w1,w2⟩ := I.weights G x hx h1 r hr
  have ho : 0 ≤ basic r := by
    apply nonneg_map
    intro wh hh
    exact OrderedRing.mul_nonneg (hw wh hh) (hs r hr wh hh)
  have he := I.erasure G x hx h1 r hr
  have hp : t.cost ≤ r.a*t.p*t.r1 + r.b*t.q*t.r2 := by
    rcases I.contacts G x hx h1 r hr with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      rw [ha,hb] <;> unfold t <;> grind
  have pay := OrderedRing.mul_le_mul_of_nonneg_left hp hnw
  have one := OrderedRing.mul_le_mul_of_nonneg_right w1 h1r
  have two := OrderedRing.mul_le_mul_of_nonneg_right w2 h2r
  unfold total
  unfold t at *
  grind

#print axioms main_of_inputs
end Cage

