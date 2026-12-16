import TransferGeometry

namespace Potts.Transfer
open scoped Classical

def interior {d : Nat} (m : Nat) (z : V d) : Prop :=
  ∀ i, (z i).natAbs < m

def boxPins {d q : Nat} (m : Nat) (a : V d) (f : State d q) : Prop :=
  ∀ z ∈ cube d m, rim m z → (f (shift a z)).1.val = 0

def boxFits {d : Nat} (m N : Nat) (a : V d) : Prop :=
  ∀ z ∈ cube d m, ∀ i, ((shift a z) i).natAbs < N

/-- Containment in the closed ambient cube allows the two rims to meet. -/
def boxFitsWeak {d : Nat} (m N : Nat) (a : V d) : Prop :=
  ∀ z ∈ cube d m, ∀ i, ((shift a z) i).natAbs ≤ N

theorem boxFits.weak {d m N : Nat} {a : V d} (h : boxFits m N a) : boxFitsWeak m N a :=
  fun z hz i => Nat.le_of_lt (h z hz i)

def touching {d : Nat} (m : Nat) (e : Edge d) : Prop :=
  interior m e.1 ∨ interior m (step e.1 e.2 1)

def unshift {d : Nat} (a z : V d) : V d := shift (fun i => -a i) z

@[simp] theorem unshiftShift {d : Nat} (a z : V d) : unshift a (shift a z) = z :=
  negShift a z

@[simp] theorem shiftUnshift {d : Nat} (a z : V d) : shift a (unshift a z) = z := by
  funext i
  simp only [shift, unshift]; omega

theorem interiorMem {d m : Nat} {z : V d} (h : interior m z) : z ∈ cube d m := by
  apply cubeBounds.mpr
  intro i
  have hi := h i
  omega

theorem rimOfMemNotInterior {d m : Nat} {z : V d} (h : z ∈ cube d m)
    (hi : ¬ interior m z) : rim m z := by
  have hh : ∃ i, ¬ (z i).natAbs < m := Classical.not_forall.mp hi
  obtain ⟨i, hi⟩ := hh
  obtain ⟨hl, hr⟩ := cubeBounds.mp h i
  exact ⟨i, by omega⟩

theorem stepInteriorMem {d m : Nat} {z : V d} (h : interior m z)
    (i : Fin d) (s : Int) (hs : -1 ≤ s ∧ s ≤ 1) : step z i s ∈ cube d m := by
  apply cubeBounds.mpr
  intro j
  have hj := h j
  unfold step
  split <;> omega

@[simp] theorem stepBack {d : Nat} (z : V d) (i : Fin d) :
    step (step z i 1) i (-1) = z := by
  funext j
  by_cases h : i = j <;> simp [step, h] <;> omega

theorem touchingMem {d m : Nat} {e : Edge d} (h : touching m e) :
    e.1 ∈ cube d m ∧ step e.1 e.2 1 ∈ cube d m := by
  rcases h with h | h
  · exact ⟨interiorMem h, stepInteriorMem h _ _ (by omega)⟩
  · exact ⟨by simpa using stepInteriorMem h e.2 (-1) (by omega), interiorMem h⟩

theorem boxFitsWeakMem {d m N : Nat} {a : V d} (h : boxFitsWeak m N a)
    {z : V d} (hz : z ∈ cube d m) : shift a z ∈ cube d N := by
  apply cubeBounds.mpr
  intro i
  have hi := h z hz i
  omega

private theorem boxFitsWeakInterior {d m N : Nat} {a z : V d}
    (ha : boxFitsWeak m N a) (hi : interior m z) : interior N (shift a z) := by
  intro i
  have hlo := ha _ (stepInteriorMem hi i (-1) (by omega)) i
  have hhi := ha _ (stepInteriorMem hi i 1 (by omega)) i
  simp [shift, step] at hlo hhi
  simp only [shift]
  omega

theorem boxFitsMem {d m N : Nat} {a : V d} (h : boxFits m N a)
    {z : V d} (hz : z ∈ cube d m) : shift a z ∈ cube d N :=
  boxFitsWeakMem h.weak hz

theorem boxFitsStepMem {d m N : Nat} {a : V d} (h : boxFits m N a)
    {z : V d} (hz : z ∈ cube d m) (i : Fin d) (s : Int) (hs : -1 ≤ s ∧ s ≤ 1) :
    step (shift a z) i s ∈ cube d N :=
  stepInteriorMem (h z hz) i s hs

theorem wrapUnique {d N : Nat} {x y : V d} (h : wrap N x = wrap N y)
    (i : Fin d) : (x i + N) % ((2*N+1 : Nat) : Int) =
       (y i + N) % ((2*N+1 : Nat) : Int) := by
  have hi := congrFun h i
  unfold wrap at hi
  omega

theorem wrapStepCongr {d N : Nat} {x y : V d} (h : wrap N x = wrap N y)
    (i : Fin d) (s : Int) : wrap N (step x i s) = wrap N (step y i s) := by
  funext j
  have hj := wrapUnique h j
  by_cases hji : i = j
  · simp only [wrap, step, ite_eq_left hji]
    rw [Int.add_right_comm _ s, Int.add_right_comm _ s, Int.add_emod, hj, ← Int.add_emod]
  · simp only [wrap, step, ite_eq_right hji, hj]

theorem unshiftWrappedStepInterior {d m N : Nat} {a x : V d} {i : Fin d}
    (ha : boxFitsWeak m N a) (hx : x ∈ cube d N)
    (hi : interior m (unshift a (wrap N (step x i 1)))) :
    wrap N (step x i 1) = step x i 1 := by
  let y := wrap N (step x i 1)
  have hy : step y i (-1) ∈ cube d N := by
    simpa using stepInteriorMem (boxFitsWeakInterior ha hi) i (-1) (by omega)
  have he : wrap N (step x i 1) = wrap N y := (wrapWrap N _).symm
  have he' := wrapStepCongr he i (-1)
  rw [stepBack, wrapCube hx, wrapCube hy] at he'
  change y = step x i 1
  rw [he']
  funext j
  by_cases h : i = j <;> simp [step, h] <;> omega

noncomputable def exchange {d q : Nat} (m N : Nat) (a b : V d)
    (f g : State d q) : State d q :=
  fun z =>
    let x := wrap N z
    let y := unshift a x
    (if interior m y then (g (shift b y)).1 else (f x).1,
      fun i => if touching m (y,i) then (g (shift b y)).2 i else (f x).2 i)

theorem exchangePeriodic {d q m N : Nat} (a b : V d) (f g : State d q) (z : V d) :
    exchange m N a b f g (wrap N z) = exchange m N a b f g z := by
  simp [exchange, wrapWrap]

theorem exchangeAt {d q m N : Nat} {a b : V d} {f g : State d q} {z : V d}
    (hz : shift a z ∈ cube d N) :
    exchange m N a b f g (shift a z) =
    (if interior m z then (g (shift b z)).1 else (f (shift a z)).1,
      fun i => if touching m (z,i) then (g (shift b z)).2 i else (f (shift a z)).2 i) := by
  simp [exchange, wrapCube hz]

theorem exchangeSpinOutside {d q m N : Nat} {a b : V d} {f g : State d q} {z : V d}
    (hz : ¬ interior m (unshift a (wrap N z)))
    (hf : ∀ x, f (wrap N x) = f x) :
    (exchange m N a b f g z).1 = (f z).1 := by
  simp [exchange, hz, hf]

theorem exchangePins {d q m N : Nat} {a b : V d} {f g : State d q}
    (ha : boxFitsWeak m N a) (hf : boxPins m a f) : boxPins m a (exchange m N a b f g) := by
  intro z hz hr
  have hi : ¬ interior m z := by
    obtain ⟨i, hi⟩ := hr
    exact fun h => (Nat.ne_of_lt (h i)) hi
  simpa only [exchangeAt (boxFitsWeakMem ha hz), ite_eq_right hi] using hf z hz hr

theorem exchangeWire {d q m N : Nat} {a b : V d} {f g : State d q}
    (ha : boxFitsWeak m N a) (hf : wired N f) : wired N (exchange m N a b f g) := by
  intro z hz hr
  rw [← shiftUnshift a z] at hz ⊢
  rw [exchangeAt hz]
  have hi : ¬ interior m (unshift a z) := by
    intro hi
    obtain ⟨i, hi'⟩ := hr
    have hh := boxFitsWeakInterior ha hi i
    rw [shiftUnshift, hi'] at hh
    exact Nat.lt_irrefl _ hh
  simpa only [ite_eq_right hi, shiftUnshift] using hf z (by simpa using hz) hr

theorem exchangeInvol {d q m N P : Nat} {a b : V d} {f g : State d q}
    (hb : boxFitsWeak m P b) (hf : ∀ z, f (wrap N z) = f z) :
    exchange m N a b (exchange m N a b f g) (exchange m P b a g f) = f := by
  funext z
  let x := wrap N z
  let y := unshift a x
  have hax : shift a y = x := shiftUnshift a x
  have ha := exchangeAt (m := m) (f := f) (g := g) (b := b) (by rw [hax]; exact wrapMem N z)
  apply Prod.ext
  · change (if interior m y then (exchange m P b a g f (shift b y)).1
        else (exchange m N a b f g x).1) = (f z).1
    by_cases h : interior m y
    · rw [ite_eq_left h, exchangeAt (boxFitsWeakMem hb (interiorMem h))]
      simp only [h, ite_true, hax, x, hf]
    · rw [ite_eq_right h, ← hax, ha]
      simp only [h, ite_false, hax, x, hf]
  · funext i
    change (if touching m (y,i) then (exchange m P b a g f (shift b y)).2 i
        else (exchange m N a b f g x).2 i) = (f z).2 i
    by_cases h : touching m (y,i)
    · rw [ite_eq_left h, exchangeAt (boxFitsWeakMem hb (touchingMem h).1)]
      simp only [h, ite_true, hax, x, hf]
    · rw [ite_eq_right h, ← hax, ha]
      simp only [h, ite_false, hax, x, hf]


private def factor {d q : Nat} (s : Odds) (f : State d q) (e : Edge d) : Nat :=
  if (f e.1).2 e.2 then
    if (f e.1).1 = (f (step e.1 e.2 1)).1 then s.u else 0
  else s.v

private theorem weightFactors {d q N : Nat} (s : Odds) (f : State d q) :
    weight s N f = ((edgeKeys d N).map (factor s f)).prod := by
  rw [weight, edgeKeys, prodFlatMap]
  simp [factor, List.map_map, Function.comp_def]

private def shiftEdge {d : Nat} (a : V d) (e : Edge d) : Edge d := (shift a e.1,e.2)
private def unshiftEdge {d : Nat} (a : V d) (e : Edge d) : Edge d := (unshift a e.1,e.2)

@[simp] private theorem unshiftShiftEdge {d : Nat} (a : V d) (e : Edge d) :
    unshiftEdge a (shiftEdge a e) = e := by
  simp [unshiftEdge, shiftEdge]

@[simp] private theorem shiftUnshiftEdge {d : Nat} (a : V d) (e : Edge d) :
    shiftEdge a (unshiftEdge a e) = e := by
  simp [unshiftEdge, shiftEdge]

private theorem exchangeSpinOnBox {d q m N : Nat} {a b : V d} {f g : State d q}
    (ha : boxFitsWeak m N a) (hf : boxPins m a f) (hg : boxPins m b g)
    {z : V d} (hz : z ∈ cube d m) :
    (exchange m N a b f g (shift a z)).1 = (g (shift b z)).1 := by
  rw [exchangeAt (boxFitsWeakMem ha hz)]
  by_cases hi : interior m z
  · simp [hi]
  · simp only [ite_eq_right hi]
    apply Fin.ext
    have hr := rimOfMemNotInterior hz hi
    exact (hf z hz hr).trans (hg z hz hr).symm

private theorem exchangeLocalFactor {d q m N : Nat} {a b : V d} {f g : State d q}
    (ha : boxFitsWeak m N a) (hf : boxPins m a f) (hg : boxPins m b g)
    (s : Odds) {e : Edge d} (he : touching m e) :
    factor s (exchange m N a b f g) (shiftEdge a e) = factor s g (shiftEdge b e) := by
  obtain ⟨h₁, h₂⟩ := touchingMem he
  have hb : (exchange m N a b f g (shift a e.1)).2 e.2 = (g (shift b e.1)).2 e.2 := by
    rw [exchangeAt (boxFitsWeakMem ha h₁)]
    exact ite_eq_left he
  simp only [factor, shiftEdge, ← shiftStep, hb, exchangeSpinOnBox ha hf hg h₁,
    exchangeSpinOnBox ha hf hg h₂]

private theorem exchangeOuterFactor {d q m N : Nat} {a b : V d} {f g : State d q}
    (ha : boxFitsWeak m N a) (hf : ∀ z, f (wrap N z) = f z)
    (s : Odds) {e : Edge d} (he : e ∈ edgeKeys d N) (ho : ¬ touching m (unshiftEdge a e)) :
    factor s (exchange m N a b f g) e = factor s f e := by
  have h₁ := (memEdgeKeys e).mp he
  have hstart : ¬ interior m (unshift a e.1) := fun h => ho (Or.inl h)
  have hend : ¬ interior m (unshift a (wrap N (step e.1 e.2 1))) := by
    intro h
    have hw := unshiftWrappedStepInterior ha h₁ h
    rw [hw] at h
    exact ho (Or.inr (by simpa [unshiftEdge, unshift, shiftStep] using h))
  have hb : (exchange m N a b f g e.1).2 e.2 = (f e.1).2 e.2 := by
    simp only [exchange, wrapCube h₁]
    exact ite_eq_right ho
  have hs : (exchange m N a b f g e.1).1 = (f e.1).1 :=
    exchangeSpinOutside (by rwa [wrapCube h₁]) hf
  simp only [factor, hb, hs, exchangeSpinOutside hend hf]

private theorem prodPerm {α : Type} {xs ys : List α} (p : xs.Perm ys) (f : α → Nat) :
    (xs.map f).prod = (ys.map f).prod := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.prod_cons, ih]
  | swap => simp [Nat.mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private noncomputable def localEdges (d m : Nat) : List (Edge d) :=
  (edgeKeys d m).filter (fun e => decide (touching m e))

private noncomputable def outerEdges {d : Nat} (m N : Nat) (a : V d) : List (Edge d) :=
  (edgeKeys d N).filter (fun e => !(decide (touching m (unshiftEdge a e))))

private theorem memLocalEdges {d m : Nat} (e : Edge d) :
    e ∈ localEdges d m ↔ touching m e := by
  simp only [localEdges, List.mem_filter, decide_eq_true_eq, memEdgeKeys]
  exact ⟨And.right, fun he => ⟨(touchingMem he).1, he⟩⟩

private theorem edgeSplit {d m N : Nat} {a : V d} (ha : boxFitsWeak m N a) :
    (edgeKeys d N).Perm ((localEdges d m).map (shiftEdge a) ++ outerEdges m N a) := by
  let p := fun e => decide (touching m (unshiftEdge a e))
  have h := (List.filter_append_perm p (edgeKeys d N)).symm
  apply h.trans
  apply List.Perm.append_right
  have hn : ((localEdges d m).map (shiftEdge a)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply ((edgeKeysNodup d m).filter _).imp
    intro x y hxy he
    exact hxy (by simpa only [unshiftShiftEdge] using congrArg (unshiftEdge a) he)
  apply (List.perm_ext_iff_of_nodup ((edgeKeysNodup d N).filter p) hn).mpr
  intro e
  simp only [List.mem_filter, p, List.mem_map, decide_eq_true_eq, memLocalEdges, memEdgeKeys]
  constructor
  · intro h
    exact ⟨unshiftEdge a e, h.2, shiftUnshiftEdge a e⟩
  · rintro ⟨k, hk, rfl⟩
    simp only [unshiftShiftEdge]
    exact ⟨boxFitsWeakMem ha (touchingMem hk).1, hk⟩

private theorem weightSplit {d q m N : Nat} {a : V d} (ha : boxFitsWeak m N a)
    (s : Odds) (f : State d q) :
    weight s N f =
      ((localEdges d m).map (fun e => factor s f (shiftEdge a e))).prod *
      ((outerEdges m N a).map (factor s f)).prod := by
  rw [weightFactors, prodPerm (edgeSplit ha), List.map_append, List.prod_append, List.map_map]
  rfl

private theorem exchangeWeightSplit {d q m N : Nat} {a b : V d} {f g : State d q}
    (ha : boxFitsWeak m N a) (hf : boxPins m a f) (hg : boxPins m b g)
    (hfp : ∀ z, f (wrap N z) = f z) (s : Odds) :
    weight s N (exchange m N a b f g) =
      ((localEdges d m).map (fun e => factor s g (shiftEdge b e))).prod *
      ((outerEdges m N a).map (factor s f)).prod := by
  rw [weightSplit ha]
  congr 2
  · apply List.map_congr_left
    intro e he
    exact exchangeLocalFactor ha hf hg s ((memLocalEdges e).mp he)
  · apply List.map_congr_left
    intro e he
    simp only [outerEdges, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at he
    exact exchangeOuterFactor ha hfp s he.1 he.2

theorem exchangeWeight {d q m N P : Nat} {a b : V d} {f g : State d q}
    (ha : boxFitsWeak m N a) (hb : boxFitsWeak m P b)
    (hf : boxPins m a f) (hg : boxPins m b g)
    (hfp : ∀ z, f (wrap N z) = f z) (hgp : ∀ z, g (wrap P z) = g z) (s : Odds) :
    weight s N (exchange m N a b f g) * weight s P (exchange m P b a g f) =
      weight s N f * weight s P g := by
  rw [exchangeWeightSplit ha hf hg hfp, exchangeWeightSplit hb hg hf hgp,
    weightSplit ha, weightSplit hb]
  ac_rfl

def reachesState {d q : Nat} (x : V d) (r : Nat) (f : State d q) : Prop :=
  reaches x r (fun e => (f e.1).2 e.2)

private theorem reachesShiftIff {d r : Nat} {a x : V d} {b b' : Edge d → Bool}
    (hb : ∀ e, dist x e.1 ≤ r → b e = b' (shift a e.1, e.2)) :
    reaches x r b ↔ reaches (shift a x) r b' := by
  constructor
  · intro h
    exact reachesShift h (fun e he htrue => (hb e he).symm.trans htrue)
  · intro h
    have h' := reachesShift (a := fun i => -a i) (b' := b) h ?_
    · simpa only [negShift] using h'
    · intro e he htrue
      have hdist : dist x (unshift a e.1) ≤ r := by
        rwa [← distShift a, shiftUnshift]
      have hbond := hb (unshift a e.1, e.2) hdist
      simp only [shiftUnshift] at hbond
      exact hbond.trans htrue

theorem exchangeReaches {d q m N r : Nat} {a b x : V d} {f g : State d q}
    (ha : boxFits m N a) (hball : ∀ z, dist x z ≤ r → interior m z) :
    reachesState (shift a x) r (exchange m N a b f g) ↔
      reachesState (shift b x) r g := by
  unfold reachesState
  let localBonds := fun e : Edge d => (g (shift b e.1)).2 e.2
  have he : reaches x r localBonds ↔
      reaches (shift a x) r (fun e => (exchange m N a b f g e.1).2 e.2) := by
    apply reachesShiftIff
    intro e he
    have hi := hball e.1 he
    rw [exchangeAt (boxFitsMem ha (interiorMem hi))]
    exact (ite_eq_left (Or.inl hi)).symm
  exact he.symm.trans (reachesShiftIff (a := b) (fun _ _ => rfl))

private noncomputable def eligible {d q : Nat} (N : Nat) (F : State d q → Prop) :
    List (State d q) := (worlds d q N).filter (fun f => decide (F f))

private theorem memEligible {d q N : Nat} {F : State d q → Prop} {f : State d q} :
    f ∈ eligible N F ↔ f ∈ worlds d q N ∧ F f := by
  simp [eligible]

private theorem massEligible {d q N : Nat} {F : State d q → Prop} (s : Odds) :
    mass d q s N F = ((eligible N F).map (weight s N)).sum := by
  unfold mass eligible
  induction worlds d q N with
  | nil => rfl
  | cons f fs ih => by_cases hf : F f <;> simp [hf, ih]

private def pairs {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

private theorem memPairs {α β : Type} {xs : List α} {ys : List β} {p : α × β} :
    p ∈ pairs xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  rcases p with ⟨x,y⟩
  simp [pairs, List.mem_flatMap, List.mem_map, and_left_comm]

private theorem pairsNodup {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (pairs xs ys).Nodup := by
  change (_ : List (α × β)).Pairwise (· ≠ ·)
  rw [pairs, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro x _
    rw [List.pairwise_map]
    exact hy.imp fun h hxy => h (congrArg Prod.snd hxy)
  · apply hx.imp
    intro x y h u hu v hv he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    exact h (congrArg Prod.fst he)

private theorem sumMulLeft {α : Type} (xs : List α) (w : α → Nat) (k : Nat) :
    (xs.map (fun x => k * w x)).sum = k * (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.mul_add]

private theorem sumMulRight {α : Type} (xs : List α) (w : α → Nat) (k : Nat) :
    (xs.map (fun x => w x * k)).sum = (xs.map w).sum * k := by
  simpa only [Nat.mul_comm _ k] using sumMulLeft xs w k

private theorem massProduct {d q N P : Nat} (s : Odds) (F G : State d q → Prop) :
    mass d q s N F * mass d q s P G =
      ((pairs (eligible N F) (eligible P G)).map
        (fun p => weight s N p.1 * weight s P p.2)).sum := by
  rw [massEligible, massEligible, pairs, sumFlatMap, ← sumMulRight]
  congr 1
  apply List.map_congr_left
  intro f _
  simp only [List.map_map, Function.comp_def, sumMulLeft]

/-- Exchange the interiors in two periodic worlds, transferring an event while
preserving the exterior conditions that pin both box rims. -/
theorem exchangeCancellation {d q m N P : Nat} {a b : V d}
    (hq : 0 < q) (ha : boxFitsWeak m N a) (hb : boxFitsWeak m P b) (s : Odds)
    {F G A B : State d q → Prop}
    (hF : ∀ {f g}, (∀ z, f (wrap N z) = f z) → F f → F (exchange m N a b f g))
    (hG : ∀ {f g}, (∀ z, g (wrap P z) = g z) → G g → G (exchange m P b a g f))
    (hpinF : ∀ {f}, F f → boxPins m a f) (hpinG : ∀ {g}, G g → boxPins m b g)
    (hA : ∀ {f g}, A (exchange m N a b f g) ↔ B g)
    (hB : ∀ {f g}, B (exchange m P b a g f) ↔ A f) :
    mass d q s N (fun f => F f ∧ A f) * mass d q s P G =
      mass d q s N F * mass d q s P (fun g => G g ∧ B g) := by
  let X := pairs (eligible N (fun f => F f ∧ A f)) (eligible P G)
  let Y := pairs (eligible N F) (eligible P (fun g => G g ∧ B g))
  let sw := fun p : State d q × State d q =>
    (exchange m N a b p.1 p.2, exchange m P b a p.2 p.1)
  have hX (p) : p ∈ X ↔
      (p.1 ∈ worlds d q N ∧ F p.1 ∧ A p.1) ∧ (p.2 ∈ worlds d q P ∧ G p.2) := by
    simp only [X, memPairs, memEligible]
  have hY (p) : p ∈ Y ↔
      (p.1 ∈ worlds d q N ∧ F p.1) ∧ (p.2 ∈ worlds d q P ∧ G p.2 ∧ B p.2) := by
    simp only [Y, memPairs, memEligible]
  have hnX : X.Nodup := pairsNodup ((worldsNodup d q N).filter _) ((worldsNodup d q P).filter _)
  have hnY : Y.Nodup := pairsNodup ((worldsNodup d q N).filter _) ((worldsNodup d q P).filter _)
  have hsw (p) : (sw p).1 ∈ worlds d q N ∧ (sw p).2 ∈ worlds d q P :=
    ⟨(worldsMem hq _).mpr (exchangePeriodic _ _ _ _),
      (worldsMem hq _).mpr (exchangePeriodic _ _ _ _)⟩
  have hinv (p) (h₁ : p.1 ∈ worlds d q N) (h₂ : p.2 ∈ worlds d q P) : sw (sw p) = p :=
    Prod.ext (exchangeInvol hb ((worldsMem hq _).mp h₁))
      (exchangeInvol ha ((worldsMem hq _).mp h₂))
  have hxy (p) (hp : p ∈ X) : sw p ∈ Y := by
    obtain ⟨⟨hf, hFp, hAp⟩, ⟨hg, hGp⟩⟩ := (hX p).mp hp
    exact (hY _).mpr ⟨⟨(hsw p).1, hF ((worldsMem hq _).mp hf) hFp⟩,
      ⟨(hsw p).2, hG ((worldsMem hq _).mp hg) hGp, hB.mpr hAp⟩⟩
  have hyx (p) (hp : p ∈ Y) : sw p ∈ X := by
    obtain ⟨⟨hf, hFp⟩, ⟨hg, hGp, hBp⟩⟩ := (hY p).mp hp
    exact (hX _).mpr ⟨⟨(hsw p).1, hF ((worldsMem hq _).mp hf) hFp, hA.mpr hBp⟩,
      ⟨(hsw p).2, hG ((worldsMem hq _).mp hg) hGp⟩⟩
  have hnmap : (X.map sw).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply hnX.imp_of_mem
    intro p z hp hz hpz h
    have ⟨⟨hp₁, _, _⟩, ⟨hp₂, _⟩⟩ := (hX p).mp hp
    have ⟨⟨hz₁, _, _⟩, ⟨hz₂, _⟩⟩ := (hX z).mp hz
    exact hpz ((hinv p hp₁ hp₂).symm.trans ((congrArg sw h).trans (hinv z hz₁ hz₂)))
  have hperm : (X.map sw).Perm Y := by
    apply (List.perm_ext_iff_of_nodup hnmap hnY).mpr
    intro p
    rw [List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hxy z hz
    · intro hp
      have ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩ := (hY p).mp hp
      exact ⟨sw p, hyx p hp, hinv p h₁ h₂⟩
  rw [massProduct, massProduct]
  change (X.map _).sum = (Y.map _).sum
  rw [← sumPerm hperm, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨⟨hf, hFp, _⟩, ⟨hg, hGp⟩⟩ := (hX p).mp hp
  exact (exchangeWeight ha hb (hpinF hFp) (hpinG hGp)
    ((worldsMem hq _).mp hf) ((worldsMem hq _).mp hg) s).symm

theorem interiorCancellation {d q m N P r : Nat} {a b x : V d}
    (hq : 0 < q) (ha : boxFits m N a) (hb : boxFits m P b)
    (hball : ∀ z, dist x z ≤ r → interior m z) (s : Odds) :
    mass d q s N (fun f => boxPins m a f ∧ reachesState (shift a x) r f) *
        mass d q s P (fun g => wired P g ∧ boxPins m b g) =
      mass d q s N (boxPins m a) *
        mass d q s P (fun g => (wired P g ∧ boxPins m b g) ∧ reachesState (shift b x) r g) :=
  exchangeCancellation hq ha.weak hb.weak s
    (fun _ hf => exchangePins ha.weak hf)
    (fun _ hg => ⟨exchangeWire hb.weak hg.1, exchangePins hb.weak hg.2⟩)
    (fun hf => hf) And.right
    (exchangeReaches ha hball) (exchangeReaches hb hball)

end Potts.Transfer
