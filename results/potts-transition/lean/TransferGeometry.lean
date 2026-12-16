import TransferWorlds
import Geometry

namespace Potts.Transfer
open scoped Classical

private theorem leSumOfMem {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with he | hh
    · simp only [List.sum_cons, ← he]; omega
    · have := ih hh
      simp only [List.sum_cons]; omega

theorem coordinateDist {d : Nat} (x y : V d) (i : Fin d) :
    (x i - y i).natAbs ≤ dist x y :=
  leSumOfMem (List.mem_map_of_mem (f := fun j : Fin d => (x j - y j).natAbs) (List.mem_finRange i))

inductive LocalPath {d : Nat} (b : Edge d → Bool) (U : V d → Prop) (x : V d) : V d → Prop
  | start : U x → LocalPath b U x x
  | forward {y} (i : Fin d) : LocalPath b U x y → b (y,i) = true →
      U (step y i 1) → LocalPath b U x (step y i 1)
  | back {y} (i : Fin d) : LocalPath b U x y → b (step y i (-1),i) = true →
      U (step y i (-1)) → LocalPath b U x (step y i (-1))

theorem LocalPath.endMem {d : Nat} {b : Edge d → Bool} {U : V d → Prop} {x y : V d}
    (h : LocalPath b U x y) : U y := by
  cases h <;> assumption

theorem LocalPath.transfer {d : Nat} {b b' : Edge d → Bool} {U U' : V d → Prop} {x y : V d}
    (h : LocalPath b U x y) (hle : ∀ x, U x → U' x)
    (hb : ∀ e, U e.1 → U (step e.1 e.2 1) → b e = true → b' e = true) :
    LocalPath b' U' x y := by
  induction h with
  | start h => exact .start (hle _ h)
  | forward i h he hr ih => exact .forward i ih (hb _ h.endMem hr he) (hle _ hr)
  | @back y i h he hr ih =>
    apply LocalPath.back i ih _ (hle _ hr)
    apply hb _ hr _ he
    have hh : step (step y i (-1)) i 1 = y := by
      funext j
      by_cases hij : i = j
      · simp [step, hij]
        omega
      · simp [step, hij]
    simpa only [hh] using h.endMem

def reaches {d : Nat} (x : V d) (r : Nat) (b : Edge d → Bool) : Prop :=
  ∃ y, LocalPath b (fun z => dist x z ≤ r) x y ∧ dist x y = r

theorem reachesMono {d r : Nat} {x : V d} {b b' : Edge d → Bool}
    (h : reaches x r b)
    (hb : ∀ e, dist x e.1 ≤ r → b e = true → b' e = true) :
    reaches x r b' := by
  obtain ⟨y, hp, hy⟩ := h
  exact ⟨y, hp.transfer (fun _ h => h) (fun e h _ => hb e h), hy⟩

theorem pathFirstRadius {d q : Nat} {f : State d q} {x y : V d}
    (h : Path f x y) (r : Nat) :
    reaches x r (fun e => (f e.1).2 e.2) ∨
      (dist x y < r ∧ LocalPath (fun e => (f e.1).2 e.2) (fun z => dist x z ≤ r) x y) := by
  induction h with
  | start =>
    by_cases hr : r = 0
    · subst r
      exact Or.inl ⟨x, .start (by simp only [geometry_dist_self, Nat.zero_le]), geometry_dist_self _⟩
    · rw [geometry_dist_self]
      exact Or.inr ⟨by omega, .start (by simp only [geometry_dist_self, Nat.zero_le])⟩
  | @forward y i h he ih =>
    rcases ih with ha | ⟨hy,hp⟩
    · exact Or.inl ha
    · have hw := geometry_dist_step x y i 1
      have hn : dist x (step y i 1) ≤ r := by simp at hw; omega
      have hpath : LocalPath (fun e => (f e.1).2 e.2) (fun z => dist x z ≤ r)
          x (step y i 1) := .forward i hp he hn
      rcases Nat.lt_or_eq_of_le hn with hlt | hEq
      · exact Or.inr ⟨hlt,hpath⟩
      · exact Or.inl ⟨_, hpath, hEq⟩
  | @back y i h he ih =>
    rcases ih with ha | ⟨hy,hp⟩
    · exact Or.inl ha
    · have hw := geometry_dist_step x y i (-1)
      have hn : dist x (step y i (-1)) ≤ r := by simp at hw; omega
      have hpath : LocalPath (fun e => (f e.1).2 e.2) (fun z => dist x z ≤ r)
          x (step y i (-1)) := .back i hp he hn
      rcases Nat.lt_or_eq_of_le hn with hlt | hEq
      · exact Or.inr ⟨hlt,hpath⟩
      · exact Or.inl ⟨_, hpath, hEq⟩

theorem LocalPath.path {d q : Nat} {f : State d q} {U : V d → Prop} {x y : V d}
    (h : LocalPath (fun e => (f e.1).2 e.2) U x y) : Path f x y := by
  induction h with
  | start => exact .start
  | forward i _ hb _ ih => exact .forward i ih hb
  | back i _ hb _ ih => exact .back i ih hb

theorem reachesIffPath {d q r : Nat} (f : State d q) (x : V d) :
    reaches x r (fun e => (f e.1).2 e.2) ↔ ∃ y, Path f x y ∧ dist x y = r := by
  constructor
  · rintro ⟨y, hy, hd⟩
    exact ⟨y, hy.path, hd⟩
  · rintro ⟨y, hy, hd⟩
    exact (pathFirstRadius hy r).resolve_right (fun h => Nat.ne_of_lt h.1 hd)

theorem reachesFromRim {d q N r : Nat} {f : State d q} (hr : r ≤ N)
    (h : ∃ y, Path f (zero d) y ∧ rim N y) :
    reaches (zero d) r (fun e => (f e.1).2 e.2) := by
  obtain ⟨y, hp, i, hi⟩ := h
  have hh := coordinateDist (zero d) y i
  simp [zero, hi] at hh
  exact (pathFirstRadius hp r).resolve_right (fun h => by omega)

def shift {d : Nat} (a x : V d) : V d := fun i => a i + x i

theorem shiftStep {d : Nat} (a x : V d) (i : Fin d) (s : Int) :
    shift a (step x i s) = step (shift a x) i s := by
  funext j
  by_cases he : i = j <;> simp [shift, step, he, Int.add_assoc]

theorem distShift {d : Nat} (a x y : V d) : dist (shift a x) (shift a y) = dist x y := by
  unfold dist
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1
  simp [shift]
  omega

theorem negShift {d : Nat} (a x : V d) : shift (fun i => -a i) (shift a x) = x := by
  funext i
  simp [shift]
  omega

theorem LocalPath.shiftBy {d : Nat} {b b' : Edge d → Bool} {U U' : V d → Prop} {x y : V d}
    (h : LocalPath b U x y) (a : V d) (hle : ∀ x, U x → U' (shift a x))
    (hb : ∀ e, U e.1 → b e = true → b' (shift a e.1,e.2) = true) :
    LocalPath b' U' (shift a x) (shift a y) := by
  induction h with
  | start hs => exact .start (hle _ hs)
  | forward i hp he hy ih =>
    rw [shiftStep]
    exact .forward i ih (hb _ hp.endMem he) (by rw [← shiftStep]; exact hle _ hy)
  | back i hp he hy ih =>
    rw [shiftStep]
    exact .back i ih (by rw [← shiftStep]; exact hb _ hy he)
      (by rw [← shiftStep]; exact hle _ hy)

theorem reachesShift {d r : Nat} {a x : V d} {b b' : Edge d → Bool}
    (h : reaches x r b)
    (hb : ∀ e, dist x e.1 ≤ r → b e = true → b' (shift a e.1,e.2) = true) :
    reaches (shift a x) r b' := by
  obtain ⟨y, hp, he⟩ := h
  exact ⟨shift a y, hp.shiftBy a (fun w hw => by rwa [distShift]) hb,
    (distShift a x y).trans he⟩

def centres (d k g : Nat) : List (V d) :=
  vectors ((List.range k).map fun j : Nat => (g : Int) * j) d

theorem centresLength (d k g : Nat) : (centres d k g).length = k^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [centres, vectors, List.length_flatMap, List.map_map, Function.comp_def,
      List.length_map, List.map_const', List.length_range, List.sum_replicate_nat, Nat.pow_succ]
    rw [← ih, Nat.mul_comm]
    rfl

theorem centreCoordinate {d k g : Nat} {x : V d} (hx : x ∈ centres d k g)
    (i : Fin d) : ∃ j : Nat, j < k ∧ (g : Int) * j = x i := by
  obtain ⟨j, hj, he⟩ := List.mem_map.mp (vectorsCoords hx i)
  exact ⟨j,List.mem_range.mp hj,he⟩

theorem centresNodup (d k : Nat) {g : Nat} (hg : 0 < g) : (centres d k g).Nodup := by
  apply vectorsNodup
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.nodup_range.imp
  intro a b hab he
  have hg' : (g : Int) ≠ 0 := by omega
  have hh := Int.eq_of_mul_eq_mul_left hg' he
  exact hab (by omega)

theorem separatedCentres {d k g r : Nat} (hg : 2*r < g) :
    (centres d k g).Pairwise (fun x y =>
      ∀ z, dist x z ≤ r → dist y z ≤ r → False) := by
  apply (centresNodup d k (show 0 < g by omega)).imp_of_mem
  intro x y hx hy hxy z hzx hzy
  have hh : ∃ i, x i ≠ y i := Classical.byContradiction fun h =>
    hxy (funext fun j => Classical.byContradiction fun h' => h ⟨j,h'⟩)
  obtain ⟨i,hi⟩ := hh
  obtain ⟨j,hj,hxj⟩ := centreCoordinate hx i
  obtain ⟨l,hl,hyl⟩ := centreCoordinate hy i
  have hxy' : (x i - y i).natAbs ≤ r+r := by
    have h1 := coordinateDist x z i
    have h2 := coordinateDist y z i
    have htri := Int.natAbs_add_le (x i - z i) (-(y i - z i))
    rw [show x i - z i + -(y i - z i) = x i - y i by omega, Int.natAbs_neg] at htri
    omega
  rw [← hxj, ← hyl, ← Int.mul_sub, Int.natAbs_mul] at hxy'
  have hn : 1 ≤ ((j : Int) - l).natAbs := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro he
    have : (j : Int) - l = 0 := Int.natAbs_eq_zero.mp he
    apply hi
    rw [← hxj, ← hyl, show (j : Int) = l by omega]
  have hbound := Nat.mul_le_mul_left g hn
  simp at hbound hxy'
  omega

theorem centreBallInside {d k g r : Nat} (hg : r < g) {x z : V d}
    (hx : x ∈ centres d k g) (hz : dist x z ≤ r) :
    ∀ i, -(g*k : Int) < z i ∧ z i < g*k := by
  intro i
  obtain ⟨j,hj,hxj⟩ := centreCoordinate hx i
  have hxi : 0 ≤ x i := by rw [← hxj]; exact Int.mul_nonneg (by omega) (by omega)
  have hxk : x i + g ≤ (g*k : Nat) := by
    rw [← hxj, Int.natCast_mul]
    calc
      (g : Int) * j + g = (g : Int)*((j : Int)+1) := by rw [Int.mul_add, Int.mul_one]
      _ ≤ _ := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hgap : g ≤ g*k := by
    simpa using Nat.mul_le_mul_left g (show 1 ≤ k by omega)
  have hco := coordinateDist x z i
  rcases Int.natAbs_eq (x i - z i) with h | h <;> omega

theorem vectorsLength {α : Type} (xs : List α) (n : Nat) :
    (vectors xs n).length = xs.length ^ n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    simp [vectors, List.length_flatMap, ih, List.map_const', List.sum_replicate_nat,
      Nat.pow_succ, Nat.mul_comm]

noncomputable def rimKeys (d m : Nat) : List (V d) :=
  (cube d m).filter fun x => decide (rim m x)

private def swapZero {d : Nat} (i j : Fin (d+1)) : Fin (d+1) :=
  if j = i then 0 else if j = 0 then i else j

private theorem swapZeroSwap {d : Nat} (i j : Fin (d+1)) :
    swapZero i (swapZero i j) = j := by
  by_cases h : i = 0
  · subst i; by_cases h' : j = 0 <;> simp [swapZero, h']
  · by_cases h' : j = i
    · subst j; simp [swapZero, Ne.symm h]
    · by_cases h'' : j = 0
      · subst j; simp [swapZero, Ne.symm h]
      · simp [swapZero, h', h'']

private def face {α : Type} {d : Nat} (xs : List α) (i : Fin (d+1)) (a : α) :
    List (Fin (d+1) → α) := (vectors xs d).map fun f =>
      fun j => Fin.cases a f (swapZero i j)

private theorem memFace {α : Type} {d : Nat} {xs : List α} {x : Fin (d+1) → α}
    (hx : x ∈ vectors xs (d+1)) (i : Fin (d+1)) : x ∈ face xs i (x i) := by
  refine List.mem_map.mpr ⟨fun j => x (swapZero i j.succ),
    vectorsMem _ (fun j => vectorsCoords hx (swapZero i j.succ)), ?_⟩
  funext j
  have h (l : Fin (d+1)) :
      Fin.cases (x i) (fun j => x (swapZero i j.succ)) l = x (swapZero i l) := by
    refine Fin.cases ?_ (fun _ => rfl) l
    by_cases hi : (0 : Fin (d+1)) = i
    · subst i; simp [swapZero]
    · simp [swapZero, hi]
  exact (h _).trans (congrArg x (swapZeroSwap i j))

private theorem rimFaceCover {d m : Nat} {x : V (d+1)} (hx : x ∈ rimKeys (d+1) m) :
    x ∈ (List.finRange (d+1)).flatMap (fun i =>
      face ((List.range (2*m+1)).map fun j : Nat => (j : Int)-m) i (m : Int) ++
        face ((List.range (2*m+1)).map fun j : Nat => (j : Int)-m) i (-(m : Int))) := by
  obtain ⟨hc, hr⟩ := List.mem_filter.mp hx
  obtain ⟨i,hi⟩ : rim m x := of_decide_eq_true hr
  refine List.mem_flatMap.mpr ⟨i,List.mem_finRange i,?_⟩
  have hf := memFace hc i
  rcases Int.natAbs_eq (x i) with h | h
  · apply List.mem_append_left
    rwa [show x i = m by omega] at hf
  · apply List.mem_append_right
    rwa [show x i = -(m : Int) by omega] at hf

theorem rimLength (d m : Nat) :
    (rimKeys (d+1) m).length ≤ 2*(d+1)*(2*m+1)^d := by
  have hn : (rimKeys (d+1) m).Nodup := (cubeNodup _ _).filter _
  apply Nat.le_trans (hn.length_le_of_subset (fun _ h => rimFaceCover h))
  simp [face, vectorsLength, List.length_flatMap, List.map_const', List.sum_replicate_nat,
    Nat.mul_assoc, Nat.mul_comm, Nat.two_mul]

theorem enoughCentres {d : Nat} (hd : 0 < d) (r L : Nat) :
    ∃ k g m : Nat, 0 < k ∧ 2*r < g ∧ m = g*k ∧
      L * ((rimKeys d m).length + 1) ≤ (centres d k g).length := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  let g := 2*r+3
  let C := 2*(j+1)*(2*g+1)^j
  let k := L*(C+1)+1
  let m := g*k
  have hk : 0 < k := by simp [k]
  refine ⟨k,g,m,hk,by simp [g],rfl,?_⟩
  have hside : 2*m+1 ≤ (2*g+1)*k := by
    simp only [m, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have hR : (rimKeys (j+1) m).length ≤ C*k^j := by
    apply Nat.le_trans (rimLength j m)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hside j))
    simp [C, Nat.mul_pow, Nat.mul_assoc]
  have hpow : 1 ≤ k^j := Nat.pow_pos hk
  have hRp : (rimKeys (j+1) m).length + 1 ≤ (C+1)*k^j := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [centresLength, Nat.pow_succ]
  apply Nat.le_trans (Nat.mul_le_mul_left L hRp)
  rw [← Nat.mul_assoc, Nat.mul_comm (L*(C+1))]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ 1)

end Potts.Transfer
