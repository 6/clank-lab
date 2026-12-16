import PackTilt
import Compensate

/- The same compensated source for both tests. -/
namespace Potts
open Reservoir
variable {d q N : Nat} {t : Odds}

def marksAt (N : Nat) (rs : List (V d)) (j : Fin q) (i : Nat) (s : V d → Fin q) :=
  ((rs.take i).filter fun x => s (wrap N x) == j).length

def source (N : Nat) (bs : List (V d)) (j : Fin q) (s : V d → Fin q) :=
  (bs.map fun x => strength d * colourCount N s x j).sum

/-- Test the next site against any nonnegative function of the earlier count.
    No moment or tail estimate is part of this input. -/
def PastBound (N : Nat) (rs : List (V d)) (j : Fin q)
    (xs : List (V d → Fin q)) (w : (V d → Fin q) → Nat) : Prop :=
  ∀ i, ∀ hi : i < rs.length, ∀ f : Nat → Nat,
    avg xs w (fun s => f (marksAt N rs j i s) *
      (if s (wrap N rs[i]) = j then 10000*q else 0)) ≤
    (10000+10*q) * avg xs w (fun s => f (marksAt N rs j i s))

theorem past_control {rs : List (V d)} {j : Fin q}
    {xs : List (V d → Fin q)} {w : (V d → Fin q) → Nat}
    (hq : 3 ≤ q) (hp : PastBound N rs j xs w) :
    Control xs w (10000*q) (10000+10*q) rs.length (marksAt N rs j) := by
  have step (i : Nat) (hi : i < rs.length) (s : V d → Fin q) :
      marksAt N rs j (i+1) s = marksAt N rs j i s +
        (if s (wrap N rs[i]) = j then 1 else 0) := by
    unfold marksAt
    rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
    by_cases he : s (wrap N rs[i]) = j <;>
      simp [he]
  refine ⟨by omega, fun s => by simp [marksAt], ?_, ?_⟩
  · intro i hi s
    rw [step i hi]
    split <;> omega
  · intro i hi
    have eq (s : V d → Fin q) :
        10000*q*(marksAt N rs j (i+1) s - marksAt N rs j i s) =
        (if s (wrap N rs[i]) = j then 10000*q else 0) := by
      rw [step i hi,Nat.add_sub_cancel_left]
      split <;> simp
    simp only [eq]
    exact hp i hi (fun a => 10000*q*a - (10000+10*q)*i)

/-- No condition for the empty list. The two nontrivial requirements
    are a one-sided conditional estimate and a centered moment. -/
def Compensated (d q : Nat) (t : Odds) (N : Nat) (hq : 0 < q)
    (bs : List (V d)) (j : Fin q) : Prop :=
  bs ≠ [] →
  let W := bs.length * strength d
  let F := W * (2*d)
  let xs := ensemble d q N hq
  let w := boltz (d := d) (q := q) t N
  ∃ rs : List (V d),
    let L := rs.length
    let T := marksAt N rs j
    2*(t.u+t.v)^F*100000000 ≤ L ∧
    PastBound N rs j xs w ∧
    Moment t xs w (fun s => source N bs j s - F*T L s/L) (W*(d/150))

theorem tilt_of_compensated (hd : 1000000000 ≤ d) (hq : 3 ≤ q) (ha : AtRisk d q t)
    (bs : List (V d)) (j : Fin q) (h : Compensated d q t N (by omega) bs j) :
    ListTilt d q t N (by omega) bs j := by
  by_cases he : bs = []
  · subst bs
    refine ⟨1,fun _ => 1,by decide,?_,?_⟩ <;> simp
  have hS (s : V d → Fin q) (_ : s ∈ ensemble d q N (by omega)) :
      source N bs j s ≤ bs.length * strength d * (2*d) := by
    rw [Nat.mul_assoc]
    have hh := Pressure.sumMono bs (f := fun x => strength d * colourCount N s x j)
      (g := fun _ => strength d * (2*d))
      (fun x _ => Nat.mul_le_mul_left _ (count_le N s x j))
    rwa [List.map_const', List.sum_replicate_nat] at hh
  have hw := Nat.le_mul_of_pos_left (strength d) (List.length_pos_iff.mpr he)
  obtain ⟨rs,hl,hr,hc⟩ := h he
  unfold ListTilt
  rw [← Nat.mul_assoc]
  exact restore hd (by omega) ha hw hS hl (past_control hq hr) hc

/-- A common finite input. The two radii need not agree. At each height
    a *single* N must work simultaneously for every admissible pack. -/
theorem uniform_of_sources (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (single : ∀ t : Odds, AtRisk d q t → q*t.v^(2*d) ≤ (t.u+t.v)^(2*d) →
      ∃ N, 0 < N ∧ ∀ x ∈ cube d N, ∀ j, Compensated d q t N (by omega) [x] j)
    (packs : ∀ t, AtRisk d q t → WorstRow d q t →
      ∀ k n, ∃ N ≥ n, ∀ xs bs, Leaves (zero d) k xs → Pack xs bs →
        Compensated d q t N (by omega) bs ⟨0,by omega⟩) : Claim d q := by
  apply uniform_of_tilts hd hq
  · intro t ha hr
    obtain ⟨N,hN,h⟩ := single t ha hr
    exact ⟨N,hN,fun x hx j => tilt_of_compensated hd (by omega) ha _ _ (h x hx j)⟩
  · intro t ha hw k n
    obtain ⟨N,hN,h⟩ := packs t ha hw k n
    exact ⟨N,hN,fun xs bs hx hb => tilt_of_compensated hd (by omega) ha _ _ (h xs bs hx hb)⟩

namespace SourceTest

structure Inputs (d q : Nat) (hq : 3 ≤ q) : Prop where
  single : ∀ t : Odds, AtRisk d q t → q*t.v^(2*d) ≤ (t.u+t.v)^(2*d) →
      ∃ N, 0 < N ∧ ∀ x ∈ cube d N, ∀ j, Compensated d q t N (by omega) [x] j
  packs : ∀ t, AtRisk d q t → WorstRow d q t →
      ∀ k n, ∃ N ≥ n, ∀ xs bs, Leaves (zero d) k xs → Pack xs bs →
        Compensated d q t N (by omega) bs ⟨0,by omega⟩

theorem main_of_inputs (hd : 1000000000 ≤ d) (hq : 3 ≤ q) :
    Inputs d q hq → Claim d q :=
  fun h => uniform_of_sources hd hq h.single h.packs

#print axioms main_of_inputs
end SourceTest

#print axioms tilt_of_compensated
#print axioms uniform_of_sources
end Potts
