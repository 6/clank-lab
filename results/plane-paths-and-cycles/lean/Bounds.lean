import Odd

namespace TwoAnchors
open Letter
variable {V : Type} {R : Ranks V} {o b i j k : V}
  {S X : Finset V} {n c p : ℕ} {t : Table V}

def Front (t : Table V) (o b : V) (u : Bool) (i j : V) :=
  t o i j b = hue u

def Rear (t : Table V) (o b : V) (v : Bool) (y z : V) :=
  mirror (t o b z y) = hue v

theorem Sheet.trans (s : Sheet R t n o b X) (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X)
    (ij : up R n o b i j) (jk : up R n o b j k) {a : Letter} (ne : a ≠ O)
    (p : t o i j b = a) (q : t o j k b = a) : t o i k b = a := by
  have f := s.g.good s.num (s.three hi hj hk ij jk)
  exact ((local_rules _ _ _ _ f.1).1 (p.trans q.symm) (p ▸ ne : t o i j b ≠ O)).trans p

theorem Sheet.reduceRear (s : Sheet R t n o b X) (hi : i ∈ X) (hj : j ∈ X)
    (ij : up R n o b i j) (v : Bool) :
    Rear t o b v j i ↔ Front t o b (!v) i j := by
  have h := (s.cut hi hj ij).apart
  unfold Rear Front
  rw [(s.g.permute h.shift).2.2.1,(s.g.permute h).2.2.1]
  cases t o i j b <;> cases v <;> decide

theorem residue {a : Letter} {v : Bool} (x : a ≠ hue v) (y : a ≠ hue (!v)) (z : a ≠ Z) :
    a = O := by
  cases a <;> cases v <;> first | rfl | contradiction

theorem frontOrders (num : Numbered R n) (g : Chart R t) (ho : o ∈ S)
    (ob : o ≠ b) (hc : 1 ≤ c) (cap : CycleCap S t c) :
    @Orders V (forward num o b) (others S o b) (Front t o b) c (c+1) := by
  let _ := forward num o b
  have s : Sheet R t n o b (others S o b) :=
    ⟨num,g,ob,fun _ h => (others_mem.mp h).2⟩
  have sub (Y) (hy : Y ⊆ others S o b) : Y ⊆ S := fun _ hi => (others_mem.mp (hy hi)).1
  have sh (Y) (hy : Y ⊆ others S o b) : Sheet R t n o b Y :=
    ⟨num,g,ob,fun i h => s.pts _ (hy h)⟩
  refine ⟨?_,fun i j => t o i j b = Z,?_,?_,?_⟩
  · intro u i hi j hj k hk ij jk
    exact s.trans hi hj hk ij jk (show hue u ≠ O by cases u <;> decide)
  · intro i hi j hj k hk ij jk
    exact s.trans hi hj hk ij jk (show Z ≠ O by decide)
  · intro Y hy h
    exact (sh Y hy).twist h (sub _ hy) hc cap
  · intro Y hy h
    apply (sh Y hy).zeros _ ho (sub _ hy) hc cap
    intro i hi j hj ij
    have hh := h i hi j hj ij
    exact residue (v := false) hh.1 hh.2.1 hh.2.2

theorem rearOrders (num : Numbered R n) (g : Chart R t) (ho : o ∈ S)
    (ob : o ≠ b) (hc : 1 ≤ c) (cap : CycleCap S t c) :
    @Orders V (backward num o b) (others S o b) (Rear t o b) c (c+1) := by
  let _ := backward num o b
  have s : Sheet R t n o b (others S o b) :=
    ⟨num,g,ob,fun _ h => (others_mem.mp h).2⟩
  have sub (Y) (hy : Y ⊆ others S o b) : Y ⊆ S := fun _ hi => (others_mem.mp (hy hi)).1
  have sh (Y) (hy : Y ⊆ others S o b) : Sheet R t n o b Y :=
    ⟨num,g,ob,fun i h => s.pts _ (hy h)⟩
  refine ⟨?_,fun i j => t o j i b = Z,?_,?_,?_⟩
  · intro u i hi j hj k hk ij jk a d
    rw [s.reduceRear hj hi ij u] at a
    rw [s.reduceRear hk hj jk u] at d
    rw [s.reduceRear hk hi (lt_trans (show up R n o b k j from jk) ij) u]
    exact s.trans hk hj hi jk ij (show hue (!u) ≠ O by cases u <;> decide) d a
  · intro i hi j hj k hk ij jk a d
    exact s.trans hk hj hi jk ij (show Z ≠ O by decide) d a
  · intro Y hy h
    apply (sh Y hy).twist _ (sub _ hy) hc cap
    exact fun i hi j hj ij => h j hj i hi ij
  · intro Y hy h
    apply (sh Y hy).zeros _ ho (sub _ hy) hc cap
    intro i hi j hj ij
    obtain ⟨a,d,e⟩ := h j hj i hi ij
    rw [(sh _ hy).reduceRear hi hj ij false] at a
    rw [(sh _ hy).reduceRear hi hj ij true] at d
    exact residue (v := true) a d e

#print axioms frontOrders
#print axioms rearOrders
end TwoAnchors
