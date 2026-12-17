import Tables
import Fibre
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

namespace Cage
open Interval Transport
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

-- For each activity, select one of the actual certificates with its
-- interval endpoints. Break ties toward the smaller activity.
noncomputable def piece (x : K) : Int × Int × Scalars := by
  classical
  exact if 132*x ≤ 11 then (0,11,piece0)
    else if 132*x ≤ 12 then (11,12,piece11) else (12,132,piece12)

noncomputable def pol (x : K) := (piece x).2.2

theorem use_piece (x : K) (hx : 0 < x) (hu : x ≤ 1) :
    Piece x (piece x).1 (piece x).2.1 ∧ correct x (pol x) := by
  unfold pol piece
  split
  · have h : Piece x 0 11 := by constructor <;> grind
    exact ⟨h, sound h piece0 test0⟩
  · split
    · have h : Piece x 11 12 := by constructor <;> grind
      exact ⟨h, sound h piece11 test11⟩
    · have h : Piece x 12 132 := by constructor <;> grind
      exact ⟨h, sound h piece12 test12⟩

noncomputable def table (x : K) (rows : List (Row K)) : Table K :=
  let p := pol x
  ⟨rows,horner x p.b / (10*cageZ x),3*horner x p.g*(4*(2*x+x^2)^2),
   x/(1+x)^2,x/(1+x),horner x p.s,horner x p.d⟩

-- The graph side supplies combinatorial data and identities. In
-- particular it need never assume a field inequality for a slack.
def matchesView (x : K) (h : K) : Prop :=
  ∃ v : List Int, h = horner x v ∧ cert (piece x).1 (piece x).2.1 v = true

structure Local (x : K) (r : Row K) : Prop where
  ordinary : ∀ wh ∈ r.ordinary, (∃ k : Nat, wh.1 = x^k) ∧ matchesView x wh.2
  noneMass : ∃ sizes : List Nat, r.noneW = (sizes.map (fun k => x^k)).sum
  singles : Nonempty (Coding K _ (pack side side) (leafCost x) x (r.noneW*r.a) r.oneW)
  doubles : Nonempty (Coding K _ side (atom x) x (r.noneW*r.b) r.twoW)
  erasing : ∃ s d : K, r.charge11 = horner x (pol x).g*s ∧
    r.charge22 = horner x (pol x).g*(d*(4*(2*x+x^2)^2)) ∧
    Nonempty (Coding K _ deletionTags (delCost x) 1 s d)
  pattern : (r.a = 3 ∧ r.b = 0) ∨ (r.a = 1 ∧ r.b = 1) ∨ (r.a = 0 ∧ r.b = 2)

structure Geometry (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] where
  rows : ∀ {n}, Graph n → K → List (Row K)
  localData : ∀ {n} (G : Graph n) (x : K), 0 < x → x ≤ 1 →
    ∀ r ∈ rows G x, Local x r
  expansion : ∀ {n}, 0 < n → ∀ (G : Graph n) (x : K), 0 < x → x ≤ 1 →
    ∃ f : List (Fin n) → Fin n → Fin n → K,
    let t := table x (rows G x)
    (t.rows.map (total t)).sum = agg (List.finRange n) (fun v =>
      agg (sets G) (root x (horner x (pol x).a) (horner x (pol x).b)
        (fun s i j => f s i j - f s j i) v))

theorem clearPrice {x y s d : K} (hy : 0 < y) (h : x*s ≤ d*y) :
    s*(x/y) ≤ d := by
  have e : y*(x/y) = x := by grind
  by_cases hh : s*(x/y) ≤ d
  · exact hh
  · have := OrderedRing.mul_pos hy (show 0 < s*(x/y)-d by grind)
    have t : y*(s*(x/y)-d) = x*s-d*y := by grind
    rw [t] at this; grind

theorem denom {x : K} (hx : 0 < x) (rows : List (Row K)) :
    10*cageZ x*(table x rows).scale = horner x (pol x).b := by
  have := z_positive hx
  have : 0 < 10*cageZ x := by grind
  change 10*cageZ x*(horner x (pol x).b / (10*cageZ x)) = _
  grind

theorem price {y : K} (x : K) (h : 0 < y) : y*(x/y) = x := by grind

noncomputable def inputs (D : Geometry K) : Inputs K where
  data G x := table x (D.rows G x)
  scaled := by
    intro n hn G x hx hu
    exact Interval.scaled hx (use_piece x hx hu).2.2.1 (denom hx _)
  transport := by
    intro n hn G x hx hu
    obtain ⟨f,hf⟩ := D.expansion hn G x hx hu
    exact Transport.transport G x _ _ (fun s i j => f s i j - f s j i)
      (by intros; grind) _ hf (z_positive hx) (use_piece x hx hu).2.1 (denom hx _)
  localSigns := by
    intro n G x hx hu
    obtain ⟨h,_,_,_,hs,hd,hpay⟩ := use_piece x hx hu
    have hp : 0 < 1+x := by grind
    have hp' := positive_power _ hp 2
    refine ⟨hs,hd,hpay (x/(1+x)^2) (x/(1+x)) (price x hp') (price x hp),?_⟩
    intro r hr wh hw
    obtain ⟨v,e,c⟩ := ((D.localData G x hx hu r hr).ordinary wh hw).2
    rw [e]; exact sign h v c
  weights := by
    intro n G x hx hu t r hr
    have H := D.localData G x hx hu r hr
    have hp : 0 < 1+x := by grind
    refine ⟨?_,?_,?_,?_⟩
    · intro wh h
      obtain ⟨k,hk⟩ := (H.ordinary wh h).1
      rw [hk]
      exact power x (by grind) _
    · obtain ⟨l,h⟩ := H.noneMass
      rw [h]
      exact nonneg_map _ _ (fun i _ => power x (by grind) i)
    · obtain ⟨a⟩ := H.singles
      have := clearPrice (positive_power _ hp 2) (singleBound hx a)
      change r.noneW*(r.a*(x/(1+x)^2)) ≤ r.oneW
      grind
    · obtain ⟨b⟩ := H.doubles
      have := clearPrice hp (doubleBound hx b)
      change r.noneW*(r.b*(x/(1+x))) ≤ r.twoW
      grind
  contacts := by
    intro n G x hx hu r hr
    exact (D.localData G x hx hu r hr).pattern
  erasure := by
    intro n G x hx hu r hr
    obtain ⟨s,d,hs,hd,⟨a⟩⟩ := (D.localData G x hx hu r hr).erasing
    rw [hs,hd]
    exact OrderedRing.mul_le_mul_of_nonneg_left (erasureBound hx a) (use_piece x hx hu).2.2.2.1

theorem main_of_geometry (D : Geometry K) : Claim K := main_of_inputs (inputs D)

#print axioms main_of_geometry
end Cage
