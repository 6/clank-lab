import Pin

namespace Potts.FK

open Potts.Transfer
open scoped Classical

variable {d q n : Nat}

private def rimHit (n : Nat) (f : State d q) : Prop :=
  ∃ x, Path f (zero d) x ∧ rim n x

private theorem pathInterior {f : State d q} (hn : 0 < n) (h : ¬ rimHit n f)
    {x : V d} (hx : Path f (zero d) x) : ∀ i, (x i).natAbs < n := by
  have advance {y : V d} (i : Fin d) (s : Int) (hs : s.natAbs = 1)
      (hyp : ∀ j, (y j).natAbs < n) (hp : Path f (zero d) (step y i s)) :
      ∀ j, (step y i s j).natAbs < n := by
    intro j
    have hne : (step y i s j).natAbs ≠ n := fun he => h ⟨_, hp, j, he⟩
    have hle : (step y i s j).natAbs ≤ (y j).natAbs + 1 := by
      by_cases hij : i = j
      · subst j
        simpa [step, hs] using Int.natAbs_add_le (y i) s
      · simp [step, hij]
    have hj := hyp j
    omega
  induction hx with
  | start => simpa [zero] using fun _ : Fin d => hn
  | forward i hp hb ih => exact advance i 1 rfl ih (.forward i hp hb)
  | back i hp hb ih => exact advance i (-1) rfl ih (.back i hp hb)

private theorem wrapStep {x y : V d} (h : wrap n x = wrap n y) (i : Fin d) (s : Int) :
    wrap n (step x i s) = wrap n (step y i s) := by
  funext j
  have hj := congrFun h j
  unfold wrap at hj
  have hm : (x j + n) % ((2*n+1 : Nat) : Int) =
      (y j + n) % ((2*n+1 : Nat) : Int) := by omega
  by_cases hij : i = j
  · simp only [wrap, step, hij, ite_true]
    rw [Int.add_right_comm _ s, Int.add_right_comm _ s, Int.add_emod, hm, ← Int.add_emod]
  · simpa [wrap, step, hij] using hj

private theorem stepUndo (x : V d) (i : Fin d) :
    step (step x i 1) i (-1) = x := by
  funext j
  by_cases hij : i = j <;> simp [step, hij] <;> omega

/-- The zero component lifted periodically from the torus. -/
private def zeroComponent (n : Nat) (f : State d q) (x : V d) : Prop :=
  ∃ y, Path f (zero d) y ∧ wrap n y = wrap n x

private theorem componentEdge {f : State d q} (hf : ∀ x, f (wrap n x) = f x)
    {x : V d} {i : Fin d} (hb : (f x).2 i = true) :
    zeroComponent n f x ↔ zeroComponent n f (step x i 1) := by
  have eqOfWrap {y z : V d} (h : wrap n y = wrap n z) : f y = f z := by
    rw [← hf y, ← hf z, h]
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨step y i 1, .forward i hy (by rwa [eqOfWrap he]), wrapStep he i 1⟩
  · rintro ⟨y, hy, he⟩
    have he' : wrap n (step y i (-1)) = wrap n x := by
      simpa only [stepUndo] using wrapStep he i (-1)
    exact ⟨step y i (-1), .back i hy (by rwa [eqOfWrap he']), he'⟩

private theorem componentAvoidsRim {f : State d q} (hn : 0 < n) (hh : ¬ rimHit n f)
    {x : V d} (hx : x ∈ cube d n) (hr : rim n x) : ¬ zeroComponent n f x := by
  rintro ⟨y, hy, he⟩
  have hi := pathInterior hn hh hy
  have hy' : y ∈ cube d n := cubeBounds.mpr fun i => by
    have h := hi i
    rcases Int.natAbs_eq (y i) with ha | ha <;> omega
  rw [wrapCube hy', wrapCube hx] at he
  exact hh ⟨y, hy, he ▸ hr⟩

private def swapColour (a b c : Fin q) : Fin q :=
  if c = a then b else if c = b then a else c

private theorem swapTwice (a b c : Fin q) : swapColour a b (swapColour a b c) = c := by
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

private theorem swapInjective (a b : Fin q) {c e : Fin q} :
    swapColour a b c = swapColour a b e ↔ c = e := by
  constructor
  · intro h
    simpa only [swapTwice] using congrArg (swapColour a b) h
  · exact congrArg (swapColour a b)

private noncomputable def recolour (n : Nat) (a b : Fin q) (f : State d q) : State d q :=
  fun x => (if zeroComponent n f x then swapColour a b (f x).1 else (f x).1, (f x).2)

private theorem pathTransfer {f g : State d q} (hb : ∀ x, (f x).2 = (g x).2)
    {x y : V d} (hp : Path f x y) : Path g x y := by
  induction hp with
  | start => exact .start
  | forward i _ ho ih => exact .forward i ih (by rwa [← hb])
  | back i _ ho ih => exact .back i ih (by rwa [← hb])

private theorem recolourPath (a b : Fin q) {f : State d q} {x y : V d} :
    Path (recolour n a b f) x y ↔ Path f x y :=
  ⟨pathTransfer (f := recolour n a b f) (g := f) (fun _ => rfl),
    pathTransfer (f := f) (g := recolour n a b f) (fun _ => rfl)⟩

private theorem recolourComponent (a b : Fin q) (f : State d q) (x : V d) :
    zeroComponent n (recolour n a b f) x ↔ zeroComponent n f x := by
  simp only [zeroComponent, recolourPath]

private theorem recolourTwice (a b : Fin q) (f : State d q) :
    recolour n a b (recolour n a b f) = f := by
  funext x
  change (if zeroComponent n (recolour n a b f) x then
      swapColour a b (recolour n a b f x).1 else (recolour n a b f x).1, (f x).2) = f x
  rw [recolourComponent]
  by_cases h : zeroComponent n f x <;> simp [recolour, h, swapTwice]

private theorem recolourWorld (hq : 0 < q) (a b : Fin q)
    {f : State d q} (hf : f ∈ worlds d q n) : recolour n a b f ∈ worlds d q n := by
  have hp := (worldsMem hq f).mp hf
  apply (worldsMem hq _).mpr
  intro x
  have hc : zeroComponent n f (wrap n x) ↔ zeroComponent n f x := by
    simp only [zeroComponent, wrapWrap]
  simp only [recolour, hc, hp x]

private theorem recolourPerm (hq : 0 < q) (a b : Fin q) :
    ((worlds d q n).map (recolour n a b)).Perm (worlds d q n) := by
  have hn := worldsNodup d q n
  have hi {f g : State d q} (h : recolour n a b f = recolour n a b g) : f = g := by
    simpa only [recolourTwice] using congrArg (recolour n a b) h
  have hm : ((worlds d q n).map (recolour n a b)).Nodup := by
    change ((worlds d q n).map (recolour n a b)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact hn.imp (fun h he => h (hi he))
  apply (List.perm_ext_iff_of_nodup hm hn).mpr
  intro f
  constructor
  · rintro hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact recolourWorld hq a b hg
  · intro hf
    exact List.mem_map.mpr ⟨_, recolourWorld hq a b hf, recolourTwice a b f⟩

private theorem recolourWeight (hq : 0 < q) (a b : Fin q) (t : Odds)
    {f : State d q} (hf : f ∈ worlds d q n) :
    weight t n (recolour n a b f) = weight t n f := by
  have hp := (worldsMem hq f).mp hf
  unfold weight
  congr 1
  apply List.map_congr_left
  intro x _
  congr 1
  apply List.map_congr_left
  intro i _
  have hb' : (recolour n a b f x).2 i = (f x).2 i := rfl
  rw [hb']
  split
  next hb =>
    have he := componentEdge hp (show (f x).2 i = true from hb)
    by_cases hc : zeroComponent n f x
    · simp [recolour, hc, he.mp hc, swapInjective]
    · have hc' : ¬ zeroComponent n f (step x i 1) := fun h => hc (he.mpr h)
      simp [recolour, hc, hc']
  next => rfl

private theorem recolourWired (hn : 0 < n) (a b : Fin q) {f : State d q}
    (hh : ¬ rimHit n f) : wired n (recolour n a b f) ↔ wired n f := by
  unfold wired
  simp only [recolour]
  exact forall_congr' fun x => forall_congr' fun hx => forall_congr' fun hr => by
    rw [ite_eq_right (componentAvoidsRim hn hh hx hr)]

private theorem recolourOrigin (a b : Fin q) (f : State d q) :
    (recolour n a b f (zero d)).1 = b ↔ (f (zero d)).1 = a := by
  have h : zeroComponent n f (zero d) := ⟨zero d, .start, rfl⟩
  have ha : swapColour a b a = b := by simp [swapColour]
  simpa only [recolour, ite_eq_left h, ha] using
    (swapInjective a b (c := (f (zero d)).1) (e := a))

private def unhitWired (n : Nat) (f : State d q) : Prop :=
  wired n f ∧ ¬ rimHit n f

private def originColour (n : Nat) (a : Fin q) (f : State d q) : Prop :=
  unhitWired n f ∧ (f (zero d)).1 = a

private noncomputable def score (t : Odds) (n : Nat) (E : State d q → Prop)
    (f : State d q) : Nat :=
  if E f then weight t n f else 0

private theorem colourMass (hq : 0 < q) (hn : 0 < n) (t : Odds) (a b : Fin q) :
    mass d q t n (originColour n a) = mass d q t n (originColour n b) := by
  have he (f : State d q) : originColour n b (recolour n a b f) ↔ originColour n a f := by
    have hh : rimHit n (recolour n a b f) ↔ rimHit n f := by
      simp only [rimHit, recolourPath]
    simp only [originColour, unhitWired, hh, recolourOrigin]
    by_cases h : rimHit n f
    · simp [h]
    · rw [recolourWired hn a b h]
  change ((worlds d q n).map (score t n (originColour n a))).sum =
    ((worlds d q n).map (score t n (originColour n b))).sum
  calc
    _ = ((worlds d q n).map (fun f => score t n (originColour n b) (recolour n a b f))).sum := by
      congr 1
      apply List.map_congr_left
      intro f hf
      simp only [score, he, recolourWeight hq a b t hf]
    _ = _ := by
      simpa only [List.map_map, Function.comp_def] using
        sumPerm (recolourPerm hq a b) (score t n (originColour n b))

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

private theorem colourPartition (t : Odds) :
    mass d q t n (unhitWired n) =
      ((List.finRange q).map (fun a => mass d q t n (originColour n a))).sum := by
  change ((worlds d q n).map (score t n (unhitWired n))).sum =
    ((List.finRange q).map
      (fun a => ((worlds d q n).map (score t n (originColour n a))).sum)).sum
  rw [sumSwap (List.finRange q) (worlds d q n)]
  congr 1
  apply List.map_congr_left
  intro f _
  by_cases h : unhitWired n f
  · simp only [score, originColour, h, true_and, ite_true]
    rw [sumOne (List.nodup_finRange q), ite_eq_left (List.mem_finRange _)]
  · simp [score, originColour, h, List.map_const', List.sum_replicate_nat]

private theorem sumMono {α : Type} (xs : List α) {g h : α → Nat} (hle : ∀ a, g a ≤ h a) :
    (xs.map g).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.add_le_add (hle a) ih

/-- On worlds in which the origin component misses the rim, its colour is uniform.
The remaining wired worlds contribute at most their whole mass to the zero-colour slice. -/
theorem wired_colour (hq : 0 < q) (hn : 0 < n) (t : Odds) :
    q * mass d q t n (fun f => wired n f ∧ (f (zero d)).1.val = 0) ≤
    mass d q t n (wired n) + q * hit d q t n := by
  let a : Fin q := ⟨0, hq⟩
  have hu : mass d q t n (unhitWired n) = q * mass d q t n (originColour n a) := by
    rw [colourPartition]
    have he := List.map_congr_left (l := List.finRange q)
      (fun b _ => colourMass (d := d) hq hn t b a)
    rw [he]
    simp [List.map_const', List.sum_replicate_nat]
  have hm : mass d q t n (unhitWired n) ≤ mass d q t n (wired n) := by
    apply sumMono (worlds d q n)
    intro f
    change score t n (unhitWired n) f ≤ score t n (wired n) f
    by_cases h : unhitWired n f
    · simp [score, h, h.1]
    · simp [score, h]
  have hs : mass d q t n (fun f => wired n f ∧ (f (zero d)).1.val = 0) ≤
      mass d q t n (originColour n a) + hit d q t n := by
    change ((worlds d q n).map (score t n (fun f => wired n f ∧ (f (zero d)).1.val = 0))).sum ≤
      ((worlds d q n).map (score t n (originColour n a))).sum +
        ((worlds d q n).map (score t n (fun f => wired n f ∧ rimHit n f))).sum
    rw [← sumAdd]
    apply sumMono
    intro f
    by_cases hw : wired n f
    · by_cases hh : rimHit n f
      · simp only [score, originColour, unhitWired, hw, hh, true_and, not_true_eq_false,
          false_and, ite_false, ite_true, Nat.zero_add]
        split <;> simp
      · have he : (f (zero d)).1 = a ↔ (f (zero d)).1.val = 0 :=
          ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
        simp [score, originColour, unhitWired, hw, hh, he]
    · simp [score, originColour, unhitWired, hw]
  calc
    _ ≤ q * (mass d q t n (originColour n a) + hit d q t n) := Nat.mul_le_mul_left q hs
    _ = mass d q t n (unhitWired n) + q * hit d q t n := by rw [Nat.mul_add, hu]
    _ ≤ _ := Nat.add_le_add_right hm _

#print axioms wired_colour

end Potts.FK
