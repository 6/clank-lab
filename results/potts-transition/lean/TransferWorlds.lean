import Vectors

namespace Potts.Transfer
open scoped Classical

theorem vectorsNodup {α : Type} {xs : List α} (hxs : xs.Nodup) (d : Nat) :
    (vectors xs d).Nodup := by
  induction d with
  | zero => simp [vectors]
  | succ d ih =>
    change (_ : List (Fin (d + 1) → α)).Pairwise (· ≠ ·)
    rw [vectors, List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      rw [List.pairwise_map]
      exact ih.imp (fun hfg he => hfg (funext fun j => congrFun he j.succ))
    · apply hxs.imp
      intro a b hab f hf g hg he
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
      exact hab (by simpa only [Fin.cases_zero] using congrFun he 0)

theorem vectorsMem {α : Type} {xs : List α} {n : Nat}
    (x : Fin n → α) (h : ∀ i, x i ∈ xs) : x ∈ vectors xs n := by
  induction n with
  | zero =>
    have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    simp [vectors, hx]
  | succ n ih =>
    rw [vectors, List.mem_flatMap]
    refine ⟨x 0, h 0, List.mem_map.mpr ⟨fun i => x i.succ, ih _ (fun i => h i.succ), ?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem vectorsCoords {α : Type} {xs : List α} {n : Nat} {x : Fin n → α}
    (h : x ∈ vectors xs n) (i : Fin n) : x i ∈ xs := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [vectors] at h
    obtain ⟨a, ha, ha'⟩ := List.mem_flatMap.mp h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha'
    exact Fin.cases ha (fun j => ih hf j) i

theorem cubeBounds {d N : Nat} {x : V d} :
    x ∈ cube d N ↔ ∀ i, -(N : Int) ≤ x i ∧ x i ≤ N := by
  constructor
  · intro hx i
    obtain ⟨k, hk, he⟩ := List.mem_map.mp (vectorsCoords hx i)
    have hlt := List.mem_range.mp hk
    omega
  · intro hx
    apply vectorsMem
    intro i
    obtain ⟨hl, hr⟩ := hx i
    have hcast : ((x i + N).toNat : Int) = x i + N := Int.toNat_of_nonneg (by omega)
    exact List.mem_map.mpr ⟨(x i + N).toNat, List.mem_range.mpr (by omega), by omega⟩

theorem wrapMem {d : Nat} (N : Nat) (x : V d) : wrap N x ∈ cube d N := by
  apply cubeBounds.mpr
  intro i
  have hm : (0 : Int) < ((2*N+1 : Nat) : Int) := by omega
  have hlo := Int.emod_nonneg (x i + N) (Int.ne_of_gt hm)
  have hhi := Int.emod_lt_of_pos (x i + N) hm
  unfold wrap
  omega

theorem wrapWrap {d : Nat} (N : Nat) (x : V d) : wrap N (wrap N x) = wrap N x :=
  wrapCube (wrapMem N x)

private theorem fieldPut {d q : Nat} (x y : V d) (a : Mark d q)
    (f : State d q) :
    (if (List.finRange d).all (fun i => y i == x i) then a else f y) =
      (if y = x then a else f y) := by
  have h : (List.finRange d).all (fun i => y i == x i) = true ↔ y = x := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    exact ⟨funext, fun e j => congrFun e j⟩
  simp only [h]

private theorem fieldsAway {d q : Nat} {marks : List (Mark d q)} {base f : State d q}
    {xs : List (V d)} (hf : f ∈ fields marks base xs) {x : V d} (hx : x ∉ xs) :
    f x = base x := by
  induction xs generalizing f with
  | nil => simp [fields] at hf; simp [hf]
  | cons y ys ih =>
    rw [fields] at hf
    obtain ⟨a, _, ha'⟩ := List.mem_flatMap.mp hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha'
    dsimp only
    rw [fieldPut, ite_eq_right (fun h => hx (List.mem_cons.mpr (Or.inl h)))]
    exact ih hg (fun h => hx (List.mem_cons_of_mem _ h))

private theorem fieldsUnique {d q : Nat} {marks : List (Mark d q)} {base : State d q}
    (hm : marks.Nodup) (xs : List (V d)) (hs : xs.Nodup) :
    (fields marks base xs).Nodup := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp hs
    change (fields marks base (x :: xs)).Pairwise (· ≠ ·)
    rw [fields, List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      rw [List.pairwise_map]
      apply (ih hs).imp_of_mem
      intro f g hf hg hfg he
      apply hfg
      funext y
      by_cases hy : y = x
      · subst y
        exact (fieldsAway hf hx).trans (fieldsAway hg hx).symm
      · have hh := congrFun he y
        rwa [fieldPut, fieldPut, ite_eq_right hy, ite_eq_right hy] at hh
    · apply hm.imp
      intro a b hab f hf g hg he
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
      exact hab (by simpa [fieldPut] using congrFun he x)

private theorem fieldsAll {d q : Nat} {marks : List (Mark d q)} {base f : State d q}
    {xs : List (V d)} (h : ∀ x, f x ∈ marks) (hbase : ∀ x, base x ∈ marks)
    (haway : ∀ x, x ∉ xs → f x = base x) : f ∈ fields marks base xs := by
  induction xs generalizing f with
  | nil =>
    have he : f = base := funext fun x => haway x (by simp)
    simp [fields, he]
  | cons x xs ih =>
    classical
    let g : State d q := fun y => if y = x then base x else f y
    have hg : ∀ y, g y ∈ marks := by
      intro y
      by_cases hy : y = x
      · subst y
        simpa [g] using hbase x
      · simp [g, hy, h y]
    rw [fields, List.mem_flatMap]
    refine ⟨f x, h x, List.mem_map.mpr ⟨g, ih hg ?_, ?_⟩⟩
    · intro y hy
      by_cases he : y = x
      · simp [g, he]
      · simp [g, he, haway y (List.not_mem_cons_of_ne_of_not_mem he hy)]
    · funext y
      rw [fieldPut]
      by_cases hy : y = x <;> simp [g, hy]

abbrev Edge (d : Nat) := V d × Fin d
abbrev Vertex (d N : Nat) := Fin (cube d N).length

def edgeKeys (d N : Nat) : List (Edge d) :=
  (cube d N).flatMap fun x => (List.finRange d).map fun i => (x,i)

theorem memEdgeKeys {d N : Nat} (e : Edge d) : e ∈ edgeKeys d N ↔ e.1 ∈ cube d N := by
  rcases e with ⟨x,i⟩
  simp [edgeKeys]

theorem edgeKeysNodup (d N : Nat) : (edgeKeys d N).Nodup := by
  change (_ : List (Edge d)).Pairwise (· ≠ ·)
  rw [edgeKeys, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro x _
    rw [List.pairwise_map]
    exact (List.nodup_finRange d).imp fun h he => h (congrArg Prod.snd he)
  · apply (cubeNodup d N).imp
    intro x y h e he f hf hef
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
    exact h (congrArg Prod.fst hef)

def vertexAt {d N : Nat} (i : Vertex d N) : V d := (cube d N)[i.val]

theorem vertexAtMem {d N : Nat} (i : Vertex d N) : vertexAt i ∈ cube d N :=
  List.getElem_mem i.isLt

noncomputable def vertexIndex (N : Nat) {d : Nat} (x : V d) : Vertex d N :=
  ⟨(cube d N).idxOf (wrap N x), List.idxOf_lt_length_iff.mpr (wrapMem N x)⟩

theorem vertexAtIndex {d N : Nat} (x : V d) : vertexAt (vertexIndex N x) = wrap N x := by
  apply List.getElem_idxOf

theorem vertexIndexAt {d N : Nat} (i : Vertex d N) : vertexIndex N (vertexAt i) = i := by
  apply Fin.ext
  apply (cubeNodup d N).eq_of_getElem_eq (vertexIndex N (vertexAt i)).isLt i.isLt
  change vertexAt (vertexIndex N (vertexAt i)) = vertexAt i
  rw [vertexAtIndex, wrapCube (vertexAtMem i)]

noncomputable def worldOf {d q N : Nat} (b : Edge d → Bool) (c : Vertex d N → Fin q) : State d q :=
  fun x => (c (vertexIndex N x), fun i => b (wrap N x, i))

theorem worldOfPeriodic {d q N : Nat} (b : Edge d → Bool) (c : Vertex d N → Fin q)
    (x : V d) : worldOf b c (wrap N x) = worldOf b c x := by
  simp [worldOf, vertexIndex, wrapWrap]

private def alphabet (d q : Nat) : List (Mark d q) :=
  (List.finRange q).flatMap fun a =>
    (vectors [true,false] d).map fun b => (a,b)

private theorem alphabetMem {d q : Nat} (a : Mark d q) : a ∈ alphabet d q := by
  rcases a with ⟨c,b⟩
  exact List.mem_flatMap.mpr ⟨c, List.mem_finRange _, List.mem_map.mpr
    ⟨b, vectorsMem b (fun i => by cases b i <;> simp), rfl⟩⟩

private theorem alphabetNodup (d q : Nat) : (alphabet d q).Nodup := by
  change (_ : List (Mark d q)).Pairwise (· ≠ ·)
  rw [alphabet, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro a _
    rw [List.pairwise_map]
    exact (vectorsNodup (by simp : ([true,false] : List Bool).Nodup) d).imp
      fun h he => h (congrArg Prod.snd he)
  · apply (List.nodup_finRange q).imp
    intro a b hab f hf g hg he
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
    exact hab (congrArg Prod.fst he)

theorem worldsNodup (d q N : Nat) : (worlds d q N).Nodup := by
  unfold worlds
  split
  next hq =>
    change ((fields (alphabet d q) _ (cube d N)).map
      (fun f : State d q => fun x => f (wrap N x))).Nodup
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (fieldsUnique (alphabetNodup d q) _ (cubeNodup d N)).imp_of_mem
    intro f g hf hg hfg he
    apply hfg
    funext x
    by_cases hx : x ∈ cube d N
    · have hh := congrFun he x
      simpa only [wrapCube hx] using hh
    · exact (fieldsAway hf hx).trans (fieldsAway hg hx).symm
  next => simp

theorem worldsMem {d q N : Nat} (hq : 0 < q) (f : State d q) :
    f ∈ worlds d q N ↔ ∀ x, f (wrap N x) = f x := by
  rw [worlds, dite_eq_left hq]
  change f ∈ (fields (alphabet d q) (fun _ => (⟨0,hq⟩, fun _ => false)) (cube d N)).map
      (fun g x => g (wrap N x)) ↔ _
  constructor
  · intro hf x
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
    exact congrArg g (wrapWrap N x)
  · intro hf
    let g : State d q := fun x =>
      if x ∈ cube d N then f x else (⟨0,hq⟩, fun _ => false)
    refine List.mem_map.mpr ⟨g, fieldsAll (fun _ => alphabetMem _) (fun _ => alphabetMem _)
      (fun x hx => by simp [g,hx]), ?_⟩
    funext x
    simpa [g, wrapMem] using hf x

noncomputable def spinOf {d q N : Nat} (f : State d q) (j : Vertex d N) : Fin q :=
  (f (vertexAt j)).1

noncomputable def bondsOf {d q : Nat} (N : Nat) (f : State d q) (e : Edge d) : Bool :=
  if e ∈ edgeKeys d N then (f e.1).2 e.2 else false

theorem worldOfInverse {d q N : Nat} (f : State d q)
    (h : ∀ x, f (wrap N x) = f x) : worldOf (bondsOf N f) (spinOf (N := N) f) = f := by
  funext x
  rw [← h x]
  simp only [worldOf, spinOf, vertexAtIndex, bondsOf]
  have he (i : Fin d) : (wrap N x,i) ∈ edgeKeys d N := by
    exact (memEdgeKeys _).mpr (wrapMem N x)
  simp only [he, ↓reduceIte]

theorem spinInverse {d q N : Nat} (b : Edge d → Bool) (c : Vertex d N → Fin q) :
    spinOf (worldOf b c) = c := by
  funext j
  simp [spinOf, worldOf, vertexIndexAt]

theorem bondsInverse {d q N : Nat} (b : Edge d → Bool) (c : Vertex d N → Fin q)
    (h : ∀ e, e ∉ edgeKeys d N → b e = false) : bondsOf N (worldOf b c) = b := by
  funext e
  by_cases he : e ∈ edgeKeys d N
  · simp [bondsOf, worldOf, he, wrapCube ((memEdgeKeys e).mp he)]
  · simp [bondsOf, he, h e he]

theorem worldOfPerm {d q N : Nat} (hq : 0 < q)
    (bs : List (Edge d → Bool)) (hb : bs.Nodup)
    (hmem : ∀ b, b ∈ bs ↔ ∀ e, e ∉ edgeKeys d N → b e = false) :
    (bs.flatMap fun b =>
      (vectors (List.finRange q) (cube d N).length).map fun c => worldOf b c).Perm
        (worlds d q N) := by
  apply (List.perm_ext_iff_of_nodup ?_ (worldsNodup d q N)).mpr
  · intro f
    constructor
    · intro hf
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hf
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      exact (worldsMem hq _).mpr (worldOfPeriodic b c)
    · intro hf
      refine List.mem_flatMap.mpr ⟨bondsOf N f, (hmem _).mpr ?_, List.mem_map.mpr
        ⟨spinOf f, vectorsMem _ (fun _ => List.mem_finRange _),
          worldOfInverse f ((worldsMem hq f).mp hf)⟩⟩
      intro e he
      simp [bondsOf, he]
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro b _
      rw [List.pairwise_map]
      exact (vectorsNodup (List.nodup_finRange q) _).imp fun h he =>
        h (by simpa only [spinInverse] using congrArg (spinOf (N := N)) he)
    · apply hb.imp_of_mem
      intro b b' hb hb' h f hf g hg he
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨c', _, rfl⟩ := List.mem_map.mp hg
      exact h (by simpa only [bondsInverse _ _ ((hmem _).mp hb),
        bondsInverse _ _ ((hmem _).mp hb')] using congrArg (bondsOf N) he)

theorem sumPerm {α : Type} {xs ys : List α} (p : xs.Perm ys) (f : α → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ h => simp [h]
  | swap x y l => simp [Nat.add_left_comm]
  | trans _ _ h g => exact h.trans g

theorem sumFlatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem prodFlatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    ((xs.flatMap f).map g).prod = (xs.map fun x => ((f x).map g).prod).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

def bondFactor (t : Odds) (b : Bool) : Nat := if b then t.u else t.v

def edgeProduct {d : Nat} (t : Odds) (keys : List (Edge d)) (b : Edge d → Bool) : Nat :=
  (keys.map fun e => bondFactor t (b e)).prod

def compatible {d q N : Nat} (keys : List (Edge d))
    (b : Edge d → Bool) (c : Vertex d N → Fin q) : Prop :=
  ∀ e ∈ keys, b e = true → c (vertexIndex N e.1) = c (vertexIndex N (step e.1 e.2 1))

theorem weightWorldOf {d q N : Nat} (t : Odds) (b : Edge d → Bool)
    (c : Vertex d N → Fin q) :
    weight t N (worldOf b c) =
      if compatible (edgeKeys d N) b c then edgeProduct t (edgeKeys d N) b else 0 := by
  unfold weight edgeProduct
  by_cases hc : compatible (edgeKeys d N) b c
  · rw [ite_eq_left hc]
    unfold edgeKeys
    rw [prodFlatMap]
    congr 1
    apply List.map_congr_left
    intro x hx
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    have he : (x,i) ∈ edgeKeys d N := (memEdgeKeys _).mpr hx
    simp only [worldOf, wrapCube hx]
    cases h : b (x,i)
    · simp [bondFactor, h]
    · simp [bondFactor, h, hc (x,i) he h]
  · rw [ite_eq_right hc]
    apply Nat.eq_zero_of_not_pos
    intro hp
    simp only [compatible, Classical.not_forall, exists_prop] at hc
    obtain ⟨⟨x,i⟩, hx, hb', hc⟩ := hc
    have hx' := (memEdgeKeys (x,i)).mp hx
    have hpx := List.prod_pos_iff_forall_pos_nat.mp hp _ (List.mem_map_of_mem hx')
    have hpi := List.prod_pos_iff_forall_pos_nat.mp hpx _ (List.mem_map_of_mem (List.mem_finRange i))
    change 0 < (if b (wrap N x,i) then
      if c (vertexIndex N x) = c (vertexIndex N (step x i 1)) then t.u else 0 else t.v) at hpi
    simp [wrapCube hx', hb', hc] at hpi

noncomputable def spinMultiplicity {d q N : Nat} (b : Edge d → Bool)
    (P : (Vertex d N → Fin q) → Prop) : Nat :=
  ((vectors (List.finRange q) (cube d N).length).filter fun c =>
    decide (P c ∧ compatible (edgeKeys d N) b c)).length

theorem massJoint {d q N : Nat} (hq : 0 < q) (t : Odds)
    (bs : List (Edge d → Bool)) (hb : bs.Nodup)
    (hmem : ∀ b, b ∈ bs ↔ ∀ e, e ∉ edgeKeys d N → b e = false)
    (A : (Edge d → Bool) → Prop) (P : (Vertex d N → Fin q) → Prop)
    (E : State d q → Prop)
    (hE : ∀ b ∈ bs, ∀ c, E (worldOf b c) ↔ A b ∧ P c) :
    mass d q t N E = (bs.map fun b =>
      if A b then edgeProduct t (edgeKeys d N) b * spinMultiplicity b P else 0).sum := by
  unfold mass
  rw [← sumPerm (worldOfPerm hq bs hb hmem), sumFlatMap]
  congr 1
  apply List.map_congr_left
  intro b hb'
  rw [List.map_map]
  simp only [Function.comp_def, hE b hb', weightWorldOf]
  by_cases ha : A b
  · simp only [ha, true_and, ↓reduceIte, spinMultiplicity]
    induction vectors (List.finRange q) (cube d N).length with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hp : P c <;> by_cases hc : compatible (edgeKeys d N) b c <;>
        simp [hp, hc, ih, Nat.mul_add, Nat.add_comm]
  · simp [ha, List.map_const', List.sum_replicate_nat]

end Potts.Transfer
