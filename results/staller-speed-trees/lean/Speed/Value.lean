import Speed.Star
namespace Star

def cutoff (ds : List Nat) := ds.sum.log2 + 1 + ds.length

theorem room (ds : List Nat) (b : Nat) (h : ds.sum ≤ 2^b) :
    ∃ m, Pack (b + ds.length) m ds := by
  induction ds with
  | nil => exact ⟨0,.nil (positive _)⟩
  | cons d ds ih =>
    rw [List.sum_cons] at h
    obtain ⟨m,p⟩ := ih (by omega)
    have l : d ≤ 2^(b + ds.length) :=
      Nat.le_trans (by omega : d ≤ 2^b) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [List.length_cons,←Nat.add_assoc]
    exact ⟨_,.cons (.right (zeroSplit p.bound)) ((_root_.below p.bound _).mpr p) (by simpa)⟩

def misses (ds : List Nat) : Nat → Nat
  | 0 => 0
  | k+1 => misses ds k + if greedy k ds then 0 else 1

def value (ds : List Nat) := misses ds (cutoff ds) + 1

theorem count (ds : List Nat) (v : Nat) (h : greedy v ds = true)
    (least : ∀ i, i < v → ¬ greedy i ds = true) (n : Nat) : misses ds n = min n v := by
  have up (i : Nat) (q : v ≤ i) : greedy i ds = true := by
    induction i with
    | zero => rwa [show v = 0 by omega] at h
    | succ i ih =>
      by_cases e : v ≤ i
      · obtain ⟨m,p⟩ := (completeGreedy ..).mp (ih e)
        exact (completeGreedy ..).mpr ⟨m,(_root_.below p.bound _).mpr p⟩
      · rwa [show v = i+1 by omega] at h
  induction n with
  | zero => simp [misses]
  | succ n ih =>
    rw [misses,ih]
    by_cases e : n < v
    · rw [ite_eq_right (least n e)]
      omega
    · rw [ite_eq_left (up n (by omega))]
      omega

theorem formula (bdk : BDK35) (ns : List Nat) :
    stallerFirst (sd (spider ns)) = some (value (ns.map Nat.succ) - 1) := by
  let ds := ns.map Nat.succ
  have h : greedy (cutoff ds) ds = true :=
    (completeGreedy ..).mpr (room ds _ (Nat.le_of_lt Nat.lt_log2_self))
  obtain ⟨v,l,g,t⟩ := leastBelow (P := fun i => greedy i ds = true) h
  obtain ⟨j,w,r⟩ := (exactValue bdk ns v).mpr g
  have e : v = j := by
    apply Classical.byContradiction
    intro d
    exact t j (by omega) ((exactValue bdk ns j).mp ⟨j,w,Nat.le_refl _⟩)
  change _ = some (value ds - 1)
  rw [value,count ds v g t,Nat.min_eq_right l,e,Nat.add_sub_cancel]
  exact w

example : value [1,1,1,1] = 5 := by decide
example : value [17,2,2,1] = 6 := by decide

end Star
