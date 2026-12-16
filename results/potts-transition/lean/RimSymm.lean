import World
import Geometry
import Vectors

namespace Potts.RimSymm

variable {d q : Nat}

private theorem vectorsMem {α : Type} {marks : List α} {n : Nat}
    (f : Fin n → α) (h : ∀ i, f i ∈ marks) : f ∈ vectors marks n := by
  induction n with
  | zero =>
    have hf : f = fun i => Fin.elim0 i := funext (fun i => Fin.elim0 i)
    simp [vectors, hf]
  | succ n ih =>
    rw [vectors, List.mem_flatMap]
    refine ⟨f 0, h 0, List.mem_map.mpr
      ⟨fun i => f i.succ, ih _ (fun i => h i.succ), ?_⟩⟩
    exact funext (fun i => Fin.cases rfl (fun _ => rfl) i)

private theorem vectorsNodup {α : Type} {marks : List α} (hmarks : marks.Nodup)
    (n : Nat) : (vectors marks n).Nodup := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    change (_ : List (Fin (n + 1) → α)).Pairwise (· ≠ ·)
    rw [vectors, List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      rw [List.pairwise_map]
      exact ih.imp (fun h heq => h (funext fun i => congrFun heq i.succ))
    · apply hmarks.imp
      intro a b hab f hf g hg heq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
      exact hab (congrFun heq 0)

private theorem wrapMemCube (N : Nat) (x : V d) : wrap N x ∈ cube d N := by
  apply vectorsMem
  intro i
  let m : Int := ((2 * N + 1 : Nat) : Int)
  have hm : 0 < m := by dsimp [m]; omega
  let k : Int := (x i + N) % m
  have hk : 0 ≤ k := Int.emod_nonneg _ (Int.ne_of_gt hm)
  have hk' : k < m := Int.emod_lt_of_pos _ hm
  apply List.mem_map.mpr
  refine ⟨k.toNat, List.mem_range.mpr ?_, ?_⟩
  · dsimp [m] at hk'
    omega
  · change (k.toNat : Int) - N = k - N
    omega

private def marks (d q : Nat) : List (Mark d q) :=
  (List.finRange q).flatMap fun a => (vectors [true, false] d).map fun b => (a, b)

private theorem memMarks (a : Mark d q) : a ∈ marks d q := by
  exact List.mem_flatMap.mpr ⟨a.1, List.mem_finRange _, List.mem_map.mpr
    ⟨a.2, vectorsMem _ (fun i => by cases a.2 i <;> simp), Prod.eta _⟩⟩

private theorem marksNodup (d q : Nat) : (marks d q).Nodup := by
  change (_ : List (Mark d q)).Pairwise (· ≠ ·)
  rw [marks, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro a _
    rw [List.pairwise_map]
    exact (vectorsNodup (by decide : [true, false].Nodup) d).imp
      (fun h heq => h (congrArg Prod.snd heq))
  · apply (List.nodup_finRange q).imp
    intro a b hab f hf g hg heq
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
    exact hab (congrArg Prod.fst heq)

private def put (x : V d) (a : Mark d q) (f : State d q) : State d q :=
  fun y => if (List.finRange d).all (fun i => y i == x i) then a else f y

private theorem putAt (x : V d) (a : Mark d q) (f : State d q) : put x a f x = a := by
  simp [put]

private theorem putAway {x y : V d} (h : y ≠ x) (a : Mark d q) (f : State d q) :
    put x a f y = f y := by
  unfold put
  apply ite_eq_right
  intro hh
  apply h
  funext i
  exact beq_iff_eq.mp (List.all_eq_true.mp hh i (List.mem_finRange i))

private theorem fieldsOutside {base f : State d q} {xs : List (V d)}
    (hf : f ∈ fields (marks d q) base xs) {y : V d} (hy : y ∉ xs) :
    f y = base y := by
  induction xs generalizing f with
  | nil =>
    have he : f = base := by simpa [fields] using hf
    rw [he]
  | cons x xs ih =>
    rw [fields, List.mem_flatMap] at hf
    obtain ⟨a, _, hf⟩ := hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    have hne : y ≠ x := fun he => hy (List.mem_cons.mpr (Or.inl he))
    exact (putAway hne a g).trans (ih hg (fun hm => hy (List.mem_cons_of_mem _ hm)))

private theorem fieldsComplete (base f : State d q) (xs : List (V d)) :
    ∃ g ∈ fields (marks d q) base xs, ∀ y ∈ xs, g y = f y := by
  induction xs with
  | nil => exact ⟨base, by simp [fields], by simp⟩
  | cons x xs ih =>
    obtain ⟨g, hg, hh⟩ := ih
    refine ⟨put x (f x) g, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨f x, memMarks _, List.mem_map.mpr ⟨g, hg, rfl⟩⟩
    · intro y hy
      by_cases h : y = x
      · subst y
        exact putAt x (f x) g
      · exact (putAway h _ _).trans (hh y ((List.mem_cons.mp hy).resolve_left h))

private theorem fieldsNodup (base : State d q) {xs : List (V d)} (hxs : xs.Nodup) :
    (fields (marks d q) base xs).Nodup := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hxs
    change ((marks d q).flatMap fun a => (fields (marks d q) base xs).map (put x a)).Pairwise (· ≠ ·)
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      rw [List.pairwise_map]
      apply List.pairwise_iff_forall_sublist.mpr
      intro f g hfg
      have hf := hfg.subset (by simp : f ∈ [f, g])
      have hg := hfg.subset (by simp : g ∈ [f, g])
      intro he
      have hne := List.pairwise_iff_forall_sublist.mp (ih hxs) hfg
      apply hne
      funext y
      by_cases hy : y = x
      · subst y
        exact (fieldsOutside hf hx).trans (fieldsOutside hg hx).symm
      · simpa only [putAway hy] using congrFun he y
    · apply (marksNodup d q).imp
      intro a b hab f hf g hg heq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
      exact hab (by simpa only [putAt] using congrFun heq x)

/-- The worlds are precisely the periodic extensions of cell assignments. -/
private theorem memWorlds {N : Nat} {f : State d q} (hq : 0 < q) :
    f ∈ worlds d q N ↔ ∀ y, f (wrap N y) = f y := by
  rw [worlds, dite_eq_left hq]
  constructor
  · intro hf y
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
    exact congrArg g (wrapCube (wrapMemCube N y))
  · intro hf
    let base : State d q := fun _ => (⟨0, hq⟩, fun _ => false)
    obtain ⟨g, hg, hagree⟩ := fieldsComplete base f (cube d N)
    exact List.mem_map.mpr ⟨g, hg, funext fun y =>
      (hagree _ (wrapMemCube N y)).trans (hf y)⟩

/-- Every periodic world occurs once in the enumeration. -/
private theorem worldsNodup (d q N : Nat) : (worlds d q N).Nodup := by
  by_cases hq : 0 < q
  · rw [worlds, dite_eq_left hq]
    let base : State d q := fun _ => (⟨0, hq⟩, fun _ => false)
    change ((fields (marks d q) base (cube d N)).map
      (fun f y => f (wrap N y))).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    apply List.pairwise_iff_forall_sublist.mpr
    intro f g hfg
    have hf := hfg.subset (by simp : f ∈ [f, g])
    have hg := hfg.subset (by simp : g ∈ [f, g])
    intro he
    apply List.pairwise_iff_forall_sublist.mp (fieldsNodup base (cubeNodup d N)) hfg
    funext y
    by_cases hy : y ∈ cube d N
    · simpa only [wrapCube hy] using congrFun he y
    · exact (fieldsOutside hf hy).trans (fieldsOutside hg hy).symm
  · simp [worlds, hq]

variable {N : Nat}

private theorem mapPermSelf {α : Type} {xs : List α} {g : α → α}
    (hn : xs.Nodup) (hmem : ∀ a, a ∈ xs.map g ↔ a ∈ xs)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, g a = g b → a = b) : (xs.map g).Perm xs := by
  have hmap : (xs.map g).Nodup := by
    change (xs.map g).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    apply List.pairwise_iff_forall_sublist.mpr
    intro a b hab he
    have ha := hab.subset (by simp : a ∈ [a, b])
    have hb := hab.subset (by simp : b ∈ [a, b])
    exact List.pairwise_iff_forall_sublist.mp hn hab (hinj a ha b hb he)
  exact (List.perm_ext_iff_of_nodup hmap hn).mpr hmem

private theorem prodPerm {as bs : List Nat} (h : as.Perm bs) : as.prod = bs.prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.mul_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem sumPerm {as bs : List Nat} (h : as.Perm bs) : as.sum = bs.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private def shift (x y : V d) : V d := fun i => x i + y i
private def neg (x : V d) : V d := fun i => -x i

private theorem shiftZero (x : V d) : shift x (zero d) = x := by
  funext i
  simp [shift, zero]

private theorem shiftNeg (x y : V d) : shift x (shift (neg x) y) = y := by
  funext i
  dsimp [shift, neg]
  omega

private theorem negShift (x y : V d) : shift (neg x) (shift x y) = y := by
  funext i
  dsimp [shift, neg]
  omega

private theorem shiftStep (x y : V d) (i : Fin d) (s : Int) :
    shift x (step y i s) = step (shift x y) i s := by
  funext j
  by_cases h : i = j <;> simp [shift, step, h, Int.add_assoc]

private theorem wrapShiftWrap (N : Nat) (x y : V d) :
    wrap N (shift x (wrap N y)) = wrap N (shift x y) := by
  funext i
  simp only [wrap, shift]
  rw [show ∀ a b : Int, x i + (a - b) + b = a + x i by intro a b; omega,
    Int.emod_add_emod]
  congr 2
  omega

private theorem wrapStep (N : Nat) (y : V d) (i : Fin d) (s : Int) :
    wrap N (step (wrap N y) i s) = wrap N (step y i s) := by
  let a : V d := step (zero d) i s
  have ha (z : V d) : step z i s = shift a z := by
    funext j
    by_cases h : i = j <;> simp [a, step, zero, shift, h, Int.add_comm]
  simpa only [ha] using wrapShiftWrap N a y

private theorem shiftCubePerm (N : Nat) (x : V d) :
    ((cube d N).map (fun y => wrap N (shift x y))).Perm (cube d N) := by
  have cancel (a b : V d) (y : V d) (h : shift a (shift b y) = y)
      (hy : y ∈ cube d N) : wrap N (shift a (wrap N (shift b y))) = y := by
    rw [wrapShiftWrap, h, wrapCube hy]
  apply mapPermSelf (cubeNodup d N)
  · intro y
    constructor
    · intro hy
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      exact wrapMemCube N (shift x z)
    · intro hy
      exact List.mem_map.mpr ⟨wrap N (shift (neg x) y), wrapMemCube N _,
        cancel x (neg x) y (shiftNeg x y) hy⟩
  · intro y hy z hz heq
    have h := congrArg (fun p => wrap N (shift (neg x) p)) heq
    exact (cancel (neg x) x y (negShift x y) hy).symm.trans
      (h.trans (cancel (neg x) x z (negShift x z) hz))

private def shiftState (x : V d) (f : State d q) : State d q := fun y => f (shift x y)

private theorem shiftWorldMem (hq : 0 < q) (x : V d)
    {f : State d q} (hf : f ∈ worlds d q N) : shiftState x f ∈ worlds d q N := by
  have hper := (memWorlds hq).mp hf
  apply (memWorlds hq).mpr
  intro y
  change f (shift x (wrap N y)) = f (shift x y)
  rw [← hper (shift x (wrap N y)), wrapShiftWrap, hper]

private theorem shiftWorldPerm (hq : 0 < q) (x : V d) :
    ((worlds d q N).map (shiftState x)).Perm (worlds d q N) := by
  apply mapPermSelf (worldsNodup d q N)
  · intro f
    constructor
    · intro hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact shiftWorldMem hq x hg
    · intro hf
      exact List.mem_map.mpr ⟨shiftState (neg x) f, shiftWorldMem hq _ hf,
        funext fun y => congrArg f (negShift x y)⟩
  · intro f _ g _ he
    funext y
    simpa only [shiftState, shiftNeg] using congrFun he (shift (neg x) y)

private theorem shiftWeight (hq : 0 < q) (t : Odds) (x : V d)
    {f : State d q} (hf : f ∈ worlds d q N) :
    weight t N (shiftState x f) = weight t N f := by
  have hper := (memWorlds hq).mp hf
  let site (y : V d) : Nat :=
    ((List.finRange d).map fun i =>
      if (f y).2 i then
        if (f y).1 = (f (step y i 1)).1 then t.u else 0
      else t.v).prod
  have hsite (y : V d) : site (wrap N y) = site y := by
    unfold site
    congr 1
    apply List.map_congr_left
    intro i _
    rw [hper y]
    have hy : f (step (wrap N y) i 1) = f (step y i 1) := by
      rw [← hper (step (wrap N y) i 1), wrapStep, hper]
    rw [hy]
  calc
    weight t N (shiftState x f) = ((cube d N).map (fun y => site (shift x y))).prod := by
      unfold weight
      congr 1
      apply List.map_congr_left
      intro y _
      unfold site
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [shiftState, shiftStep]
    _ = ((cube d N).map (fun y => site (wrap N (shift x y)))).prod := by
      congr 1
      exact List.map_congr_left (fun y _ => (hsite (shift x y)).symm)
    _ = weight t N f := by
      change _ = ((cube d N).map site).prod
      simpa only [List.map_map, Function.comp_def] using
        prodPerm ((shiftCubePerm N x).map site)

private theorem pathShift {f g : State d q} (x : V d)
    (hbits : ∀ y i, (g y).2 i = (f (shift x y)).2 i)
    {a b : V d} (h : Path g a b) : Path f (shift x a) (shift x b) := by
  induction h with
  | start => exact Path.start
  | forward i _ hb ih =>
    rw [hbits] at hb
    rw [shiftStep]
    exact Path.forward i ih hb
  | back i _ hb ih =>
    rw [hbits, shiftStep] at hb
    rw [shiftStep]
    exact Path.back i ih hb

private theorem centerDist (x y : V d) : dist (zero d) y = dist x (shift x y) := by
  rw [← shifted_dist x (shift x y)]
  congr 1
  funext i
  change y i = x i + y i - x i
  omega

private def reaches (x : V d) (r : Nat) (f : State d q) : Prop :=
  ∃ y, Path f x y ∧ dist x y = r

private theorem shiftReaches (x : V d) (r : Nat) (f : State d q) :
    reaches (zero d) r (shiftState x f) ↔ reaches x r f := by
  constructor
  · rintro ⟨y, hy, hdr⟩
    have h := pathShift x (f := f) (fun _ _ => rfl) hy
    rw [shiftZero] at h
    exact ⟨shift x y, h, (centerDist x y).symm.trans hdr⟩
  · rintro ⟨y, hy, hdr⟩
    have h := pathShift (neg x) (f := shiftState x f)
      (fun z i => by simp only [shiftState, shiftNeg]) hy
    have hx : shift (neg x) x = zero d := by
      simpa only [shiftZero] using negShift x (zero d)
    rw [hx] at h
    exact ⟨shift (neg x) y, h, by rwa [centerDist, shiftNeg]⟩

open scoped Classical

private noncomputable def score (t : Odds) (N : Nat) (E : State d q → Prop)
    (f : State d q) : Nat := if E f then weight t N f else 0

private theorem massReindex (t : Odds) (g : State d q → State d q)
    {E F : State d q → Prop} (hp : ((worlds d q N).map g).Perm (worlds d q N))
    (hw : ∀ f ∈ worlds d q N, weight t N (g f) = weight t N f)
    (he : ∀ f ∈ worlds d q N, E f ↔ F (g f)) :
    mass d q t N E = mass d q t N F := by
  change ((worlds d q N).map (score t N E)).sum =
    ((worlds d q N).map (score t N F)).sum
  have hmap : (worlds d q N).map (score t N E) =
      (worlds d q N).map (fun f => score t N F (g f)) := by
    apply List.map_congr_left
    intro f hf
    simp only [score, hw f hf]
    rw [he f hf]
  rw [hmap]
  simpa only [List.map_map, Function.comp_def] using sumPerm (hp.map (score t N F))

private theorem translatedMass (hq : 0 < q) (t : Odds) (x : V d) (r : Nat) :
    mass d q t N (reaches x r) = mass d q t N (reaches (zero d) r) :=
  massReindex t (shiftState x) (shiftWorldPerm hq x) (fun _ hf => shiftWeight hq t x hf)
    (fun f _ => (shiftReaches x r f).symm)

private def swapColour (a b c : Fin q) : Fin q :=
  if c = a then b else if c = b then a else c

private theorem swapColourTwice (a b c : Fin q) :
    swapColour a b (swapColour a b c) = c := by
  by_cases hab : a = b
  · subst b
    by_cases h : c = a <;> simp [swapColour, h]
  · by_cases ha : c = a
    · subst c
      simp [swapColour, Ne.symm hab]
    · by_cases hb : c = b
      · subst c
        simp [swapColour, Ne.symm hab]
      · simp [swapColour, ha, hb]

private def recolour (a b : Fin q) (f : State d q) : State d q :=
  fun y => (swapColour a b (f y).1, (f y).2)

private theorem recolourTwice (a b : Fin q) (f : State d q) :
    recolour a b (recolour a b f) = f := by
  funext y
  simp [recolour, swapColourTwice]

private theorem recolourMem (hq : 0 < q) (a b : Fin q)
    {f : State d q} (hf : f ∈ worlds d q N) : recolour a b f ∈ worlds d q N := by
  apply (memWorlds hq).mpr
  intro y
  unfold recolour
  rw [(memWorlds hq).mp hf y]

private theorem recolourPerm (hq : 0 < q) (a b : Fin q) :
    ((worlds d q N).map (recolour a b)).Perm (worlds d q N) := by
  apply mapPermSelf (worldsNodup d q N)
  · intro f
    constructor
    · intro hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact recolourMem hq a b hg
    · intro hf
      exact List.mem_map.mpr ⟨recolour a b f, recolourMem hq a b hf, recolourTwice a b f⟩
  · intro f _ g _ he
    simpa only [recolourTwice] using congrArg (recolour a b) he

private theorem recolourWeight (t : Odds) (a b : Fin q) (f : State d q) :
    weight t N (recolour a b f) = weight t N f := by
  have hinj (c e : Fin q) : swapColour a b c = swapColour a b e ↔ c = e := by
    constructor
    · intro h
      simpa only [swapColourTwice] using congrArg (swapColour a b) h
    · exact congrArg (swapColour a b)
  unfold weight
  congr 1
  apply List.map_congr_left
  intro y _
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [recolour, hinj]

private theorem recolourPath (a b : Fin q) {f : State d q} {x y : V d} :
    Path (recolour a b f) x y ↔ Path f x y := by
  have forget {g : State d q} (h : Path (recolour a b g) x y) : Path g x y := by
    induction h with
    | start => exact Path.start
    | forward i _ hb ih => exact Path.forward i ih hb
    | back i _ hb ih => exact Path.back i ih hb
  refine ⟨forget, fun h => forget (g := recolour a b f) ?_⟩
  rwa [recolourTwice]

private def colourEvent (a : Fin q) (r : Nat) (f : State d q) : Prop :=
  (f (zero d)).1 = a ∧ reaches (zero d) r f

private theorem colourMass (hq : 0 < q) (t : Odds) (r : Nat) (a b : Fin q) :
    mass d q t N (colourEvent a r) = mass d q t N (colourEvent b r) := by
  apply massReindex t (recolour a b) (recolourPerm hq a b) (fun f _ => recolourWeight t a b f)
  intro f _
  have hs : (recolour a b f (zero d)).1 = b ↔ (f (zero d)).1 = a := by
    change swapColour a b (f (zero d)).1 = b ↔ _
    constructor
    · intro h
      have hh := congrArg (swapColour a b) h
      rw [swapColourTwice] at hh
      exact hh.trans (by by_cases he : b = a <;> simp [swapColour, he])
    · intro h
      simp [h, swapColour]
  have hr : reaches (zero d) r (recolour a b f) ↔ reaches (zero d) r f := by
    unfold reaches
    simp only [recolourPath]
  simp only [colourEvent, hs, hr]

private theorem sumOne {α : Type} [DecidableEq α] {xs : List α} {a : α}
    (hn : xs.Nodup) (v : Nat) :
    (xs.map (fun b => if a = b then v else 0)).sum = if a ∈ xs then v else 0 := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨hb, hxs⟩ := List.nodup_cons.mp hn
    by_cases he : a = b
    · subst b
      simp [ih hxs, hb]
    · simp [ih hxs, he]

private theorem sumAdd {α : Type} (xs : List α) (g h : α → Nat) :
    (xs.map (fun a => g a + h a)).sum = (xs.map g).sum + (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ac_rfl

private theorem sumSwap {α β : Type} (xs : List α) (ys : List β) (g : α → β → Nat) :
    (xs.map (fun a => (ys.map (g a)).sum)).sum =
      (ys.map (fun b => (xs.map (fun a => g a b)).sum)).sum := by
  induction xs with
  | nil => simp [List.map_const']
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, sumAdd]

private theorem colourPartition (t : Odds) (r : Nat) :
    mass d q t N (reaches (zero d) r) =
      ((List.finRange q).map (fun a => mass d q t N (colourEvent a r))).sum := by
  change ((worlds d q N).map (score t N (reaches (zero d) r))).sum =
    ((List.finRange q).map (fun a => ((worlds d q N).map (score t N (colourEvent a r))).sum)).sum
  rw [sumSwap (List.finRange q) (worlds d q N)]
  congr 1
  apply List.map_congr_left
  intro f _
  by_cases hr : reaches (zero d) r f
  · simp only [score, colourEvent, hr, and_true, ite_true]
    rw [sumOne (List.nodup_finRange q), ite_eq_left (List.mem_finRange _)]
  · simp only [score, colourEvent, hr, and_false, ite_false, List.map_const',
      List.sum_replicate_nat, Nat.mul_zero]

private theorem colourAtZero (hq : 0 < q) (t : Odds) (r : Nat) :
    mass d q t N (reaches (zero d) r) = q * mass d q t N (Cross (zero d) r) := by
  let a : Fin q := ⟨0, hq⟩
  have he : colourEvent (d := d) a r = Cross (zero d) r := by
    funext f
    apply propext
    unfold colourEvent Cross reaches
    exact and_congr_left' ⟨fun h => congrArg Fin.val h, fun h => Fin.ext (show _ = a.val from h)⟩
  rw [colourPartition]
  have hm : (List.finRange q).map (fun b => mass d q t N (colourEvent b r)) =
      (List.finRange q).map (fun _ => mass d q t N (colourEvent a r)) :=
    List.map_congr_left (fun b _ => colourMass hq t r b a)
  rw [hm, he]
  simp [List.map_const', List.sum_replicate_nat]

end Potts.RimSymm

namespace Potts

theorem torusSymmetry {d q N r : Nat} (hq : 0 < q) (t : Odds) (x : V d) :
    mass d q t N (fun f => ∃ y, Path f x y ∧ dist x y = r) = q * mass d q t N (Cross (zero d) r) :=
  (RimSymm.translatedMass hq t x r).trans (RimSymm.colourAtZero hq t r)

#print axioms torusSymmetry

end Potts
