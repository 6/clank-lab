import HomCycleAnswer
import HomCycleMachine
import HomPinnedPathCost
namespace HomHardness.Blocks.CycleMachine
open BipartiteInput GeneralPathEncoding Serialize PinnedPathMachine CyclePost

def layerCoef (a b : ℕ) := 40*(a+b+1)
def layersCoef : List (ℕ × ℕ) → ℕ
 | [] => 1
 | z::zs => layersCoef zs+layerCoef z.1 z.2
def leafCoef : List (ℕ × ℕ) → ℕ
 | [] => 1
 | z::zs => leafCoef zs+z.1+z.2+30

theorem layer_bound (a b l r t : ℕ) (ht : l+r ≤ t) :
    layerWork a b l r ≤ layerCoef a b*(1+t)^2 := by
  have hh := loopCost_bound (edgeWork a b (l+r)) (l+r)
    (10*(a+b)*t+20*t+8*(a+b)+16) (by
      intro i hi
      unfold edgeWork
      have h := Nat.mul_le_mul_left (10*(a+b)) ht
      omega)
  unfold layerWork layerCoef
  have hmul := Nat.mul_le_mul ht (Nat.le_refl (10*(a+b)*t+20*t+8*(a+b)+16+1))
  nlinarith

theorem layers_bound (zs : List (ℕ × ℕ)) (l r t : ℕ) (ht : l+r ≤ t) :
    layersWork l r zs ≤ layersCoef zs*(1+t)^2 := by
  induction zs with
  | nil => simp only [layersWork,layersCoef]; nlinarith
  | cons z zs ih =>
    have hh := layer_bound z.1 z.2 l r t ht
    simp only [layersWork,layersCoef]
    nlinarith

theorem leaf_bound (cs : List (ℕ × ℕ)) (l r e t : ℕ) (ht : l+r ≤ t) :
    leafPinsWork l r e cs ≤ leafCoef cs*(1+t) := by
  induction cs with
  | nil => simp [leafPinsWork,leafCoef]
  | cons z cs ih =>
    simp only [leafPinsWork,PinnedPathMachine.fillWork_eq,leafCoef]
    simp only [value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,PinnedPath.vals,
      Nat.add_zero,List.length_cons,unary,List.length_append,List.length_replicate,
      List.length_nil]
    have hl : l ≤ t := by omega
    have hr : r ≤ t := by omega
    have h1 := Nat.mul_le_mul_left (z.1+9) hl
    have h2 := Nat.mul_le_mul_left (z.2+9) hr
    nlinarith

def postCoef (cs zs : List (ℕ × ℕ)) :=
  leafCoef cs+layersCoef zs+22*cs.length+18*zs.length+130

theorem post_bound (l r e t : ℕ) (cs zs es : List (ℕ × ℕ))
    (ht : l+r ≤ t) (he : e ≤ t) (hlen : es.length=e)
    (hes : ∀ z ∈ es, z.1 ≤ 2*t ∧ z.2 ≤ 2*t) :
    postWork l r e cs zs es ≤ postCoef cs zs*(1+t)^2 := by
  have hleaf := leaf_bound cs l r e t ht
  have hlayers := layers_bound zs l r t ht
  have hparse := parseWork_bound es (2*t) hes
  rw [hlen] at hparse
  have hparse' : PinnedPath.parseWork es ≤ 1+t*(64*t+29) := by
    have hh := Nat.mul_le_mul_right (32*(2*t)+29) he
    nlinarith
  have hroot : PinnedPath.fillWork (PinnedPath.vals l r e 0 0 0) (roots cs.length) [false] =
      8*cs.length*(l+r)+4*cs.length+2 := by
    rw [fillWork_eq,roots_value]
    simp only [roots,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    ring
  have hN := Nat.mul_le_mul_left (8*cs.length) ht
  have hHc := Nat.mul_le_mul_left (10*cs.length) ht
  have hHz := Nat.mul_le_mul_left (10*zs.length) ht
  have hlc := Nat.mul_le_mul_left (leafCoef cs) (show 1+t ≤ (1+t)^2 by nlinarith)
  unfold postWork pinsWork headersWork postCoef
  rw [hroot]
  nlinarith

def coefficient (cs zs : List (ℕ × ℕ)) :=
  PinnedPathMachine.coefficient 0 0 0 + postCoef cs zs

theorem work_polynomial (g : BipartiteInput) (cs zs : List (ℕ × ℕ)) :
    work cs zs g+1 ≤ coefficient cs zs*(1+g.encode.length)^2 := by
  obtain ⟨hN,he⟩ := input_bounds g
  have hs := PathMatrix.machine_work_bound 0 g
  change scanWork 0 g+1 ≤ scanPoly 0 g.encode.length at hs
  have hs' : scanPoly 0 g.encode.length ≤
      PinnedPathMachine.coefficient 0 0 0*(1+g.encode.length)^2 := by
    unfold scanPoly PathMatrix.unit PinnedPathMachine.coefficient coefA coefB coefC
    nlinarith
  have hp := post_bound g.left g.right (edges g).length g.encode.length cs zs (pathPairs g 0)
    hN he (by simpa using pathPairs_length g 0) (by
      intro z hz
      obtain ⟨h1,h2⟩ := pathPairs_bound g 0 z hz
      have hNg : GeneralPathEncoding.N g 0=2*(g.left+g.right) := by simp [GeneralPathEncoding.N]; ring
      rw [hNg] at h1 h2
      omega)
  unfold work coefficient
  nlinarith

open HomTransfer HomRelCode
open CycleEncoding
variable {h : ℕ} {H : SimpleGraph (Fin h)} {k : ℕ} [NeZero k]
theorem machine_query (c : Cycle H k) (g : BipartiteInput) :
    (machine (colors c) (layers k)).execute (fun _ => none)
      (work (colors c) (layers k) g+1) g.encode=some ((outputQuery g k c).encode [()]) := by
  rw [CycleEncoding.outputQuery_encode]
  exact machine_exec (colors c) (layers k) g

theorem polyWordMap (c : Cycle H k) :
    PolyWordMap BipartiteInput.encode (fun q => q.encode [()]) (fun g => outputQuery g k c) := by
  refine ⟨machine (colors c) (layers k),coefficient (colors c) (layers k),2,?_⟩
  intro g
  have hb := work_polynomial g (colors c) (layers k)
  have hx := Machine.execute_mono (machine (colors c) (layers k)) (fun _ => none)
    (work (colors c) (layers k) g+1)
    (coefficient (colors c) (layers k)*(1+g.encode.length)^2-(work (colors c) (layers k) g+1))
    g.encode _ (machine_query c g)
  simpa only [Nat.add_sub_of_le hb] using hx
#print axioms polyWordMap
end HomHardness.Blocks.CycleMachine
