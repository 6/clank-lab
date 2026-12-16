/- Finite Potts estimates. -/
import Site
import Geometry
import World
import SliceMass

namespace Potts
open scoped Classical
open SliceFinite

private def neighbours {d : Nat} (x : V d) : List (V d) :=
  (List.finRange d).flatMap fun i => [step x i 1, step x i (-1)]

private def incident {d : Nat} (x : V d) : List (Edge d) :=
  (List.finRange d).flatMap fun i => [(x, i), (step x i (-1), i)]

private theorem neighbours_length {d : Nat} (x : V d) : (neighbours x).length = 2*d := by
  simp [neighbours, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.mul_comm]

private theorem step_ne {d : Nat} (x : V d) (i : Fin d) (s : Int) (hs : s ≠ 0) :
    step x i s ≠ x := by
  intro h
  have hi := congrFun h i
  simp only [step, ite_true] at hi
  omega

private theorem step_cancel {d : Nat} (x : V d) (i : Fin d) (s : Int) :
    step (step x i s) i (-s) = x := by
  funext j
  by_cases h : i = j <;> simp [step, h, Int.add_neg_cancel_right]

private theorem step_mem {d N : Nat} {x : V d} (hx : dist (zero d) x < N) (i : Fin d)
    (s : Int) (hs : s.natAbs ≤ 1) : step x i s ∈ cube d N :=
  cube_dist (Nat.le_trans (geometry_dist_step _ _ _ _) (by omega))

private theorem wrap_step {d : Nat} (N : Nat) (z : V d) (i : Fin d) (s : Int) :
    wrap N (step (wrap N z) i s) = wrap N (step z i s) := by
  funext j
  by_cases h : i = j
  · simp only [wrap, step, h, ite_true]
    rw [show (z j + N) % ((2*N+1 : Nat) : Int) - N + s + N =
      (z j + N) % ((2*N+1 : Nat) : Int) + s by omega, Int.emod_add_emod]
    rw [show z j + s + (N : Int) = z j + N + s by omega]
  · simp only [wrap, step, h, ite_false, Int.sub_add_cancel, Int.emod_emod]

private theorem mem_incident {d : Nat} {x : V d} {e : Edge d} :
    e ∈ incident x ↔ e.1 = x ∨ e.1 = step x e.2 (-1) := by
  rcases e with ⟨z, i⟩
  simp only [incident, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨h, hj⟩ | ⟨h, hj⟩⟩ <;> subst j
    · exact Or.inl h
    · exact Or.inr h
  · intro h
    rcases h with h | h
    · exact ⟨i, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨i, Or.inr ⟨h, rfl⟩⟩

private theorem incident_nodup {d : Nat} (x : V d) : (incident x).Nodup := by
  change (incident x).Pairwise (· ≠ ·)
  rw [incident, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    have hn := step_ne x i (-1) (by decide)
    simp [Ne.symm hn]
  · apply (List.nodup_finRange d).imp
    intro i j hij e he e' he' heq
    have hi : e.2 = i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h | h <;> rw [h]
    have hj : e'.2 = j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with h | h <;> rw [h]
    exact hij (hi.symm.trans ((congrArg Prod.snd heq).trans hj))

private noncomputable def nonincident {d : Nat} (N : Nat) (x : V d) : List (Edge d) :=
  (edges d N).filter fun e => decide (e ∉ incident x)

private theorem edge_partition {d N : Nat} {x : V d} (hx : dist (zero d) x < N) :
    (edges d N).Perm (incident x ++ nonincident N x) := by
  have hn : (incident x ++ nonincident N x).Nodup := by
    refine List.nodup_append.mpr ⟨incident_nodup x, (edges_nodup d N).filter _, ?_⟩
    intro e he e' he' h
    subst e'
    exact (of_decide_eq_true (List.mem_filter.mp he').2) he
  apply (List.perm_ext_iff_of_nodup (edges_nodup d N) hn).mpr
  intro e
  simp only [List.mem_append, nonincident, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro he
    by_cases hi : e ∈ incident x
    · exact Or.inl hi
    · exact Or.inr ⟨he, hi⟩
  · intro h
    rcases h with hi | ⟨he, _⟩
    · rw [mem_edges]
      rcases mem_incident.mp hi with h | h
      · rw [h]
        exact cube_dist (by omega)
      · rw [h]
        exact step_mem hx e.2 (-1) (by decide)
    · exact he

private theorem nonincident_ends {d N : Nat} {x : V d} (hx : dist (zero d) x < N)
    {e : Edge d} (he : e ∈ nonincident N x) :
    e.1 ≠ x ∧ wrap N (step e.1 e.2 1) ≠ x := by
  obtain ⟨hedge, hout⟩ := List.mem_filter.mp he
  have hn := of_decide_eq_true hout
  refine ⟨fun h => hn (mem_incident.mpr (Or.inl h)), ?_⟩
  intro h
  apply hn
  apply mem_incident.mpr
  right
  calc
    e.1 = wrap N e.1 := (wrapCube (mem_edges _ |>.mp hedge)).symm
    _ = wrap N (step (step e.1 e.2 1) e.2 (-1)) := by
      rw [show step (step e.1 e.2 1) e.2 (-1) = e.1 from step_cancel e.1 e.2 1]
    _ = wrap N (step x e.2 (-1)) := by
      rw [← wrap_step N (step e.1 e.2 1) e.2 (-1), h]
    _ = step x e.2 (-1) := wrapCube (step_mem hx e.2 (-1) (by decide))

private def neighbourCount {d q : Nat} (x : V d) (s : V d → Fin q) (a : Fin q) : Nat :=
  ((neighbours x).filter fun y => s y == a).length

private theorem neighbourCounts_sum {d q : Nat} (x : V d) (s : V d → Fin q) :
    ((List.finRange q).map (neighbourCount x s)).sum = 2*d := by
  have h := sum_color_counts ((neighbours x).map s)
  simp only [List.filter_map, List.length_map, Function.comp_def, neighbours_length] at h
  exact h

private noncomputable def exteriorWeight {d q N : Nat} (t : Odds) (x : V d) (s : V d → Fin q) :=
  ((nonincident N x).map (spinFactor t N s)).prod

private theorem spin_product_at {d q N : Nat} (t : Odds) {x : V d}
    (hx : dist (zero d) x < N) (s : V d → Fin q) (a : Fin q) :
    ((edges d N).map (spinFactor t N (setAt x a s))).prod =
      exteriorWeight (N := N) t x s * localWeight d t (neighbourCount x s a) := by
  rw [((edge_partition hx).map (spinFactor t N (setAt x a s))).prod_nat,
    List.map_append, List.prod_append, Nat.mul_comm]
  have hout : (nonincident N x).map (spinFactor t N (setAt x a s)) =
      (nonincident N x).map (spinFactor t N s) := by
    apply List.map_congr_left
    intro e he
    obtain ⟨hsrc, hdst⟩ := nonincident_ends hx he
    simp only [spinFactor, setAt_other hsrc, setAt_other hdst]
  rw [hout]
  change exteriorWeight (N := N) t x s * _ = exteriorWeight (N := N) t x s * _
  congr 1
  have hlocal :
      ((incident x).map (spinFactor t N (setAt x a s))).prod =
        ((neighbours x).map fun y => if s y == a then t.u + t.v else t.v).prod := by
    rw [incident, neighbours, prod_flatMap, prod_flatMap]
    congr 1
    apply List.map_congr_left
    intro i _
    have hplus := wrapCube (step_mem hx i 1 (by decide))
    have hret : step (step x i (-1)) i 1 = x := step_cancel x i (-1)
    have hwrap := wrapCube (cube_dist (Nat.le_of_lt hx))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, spinFactor,
      hplus, hret, hwrap, setAt_self, setAt_other (step_ne x i 1 (by decide)),
      setAt_other (step_ne x i (-1) (by decide)), beq_iff_eq]
    by_cases he : a = s (step x i 1)
    · simp [he]
    · simp [he, Ne.symm he]
  rw [hlocal, prod_indicator, neighbours_length]
  rfl


private theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (w : α → β → Nat) :
    (xs.map fun x => (ys.map (w x)).sum).sum =
      (ys.map fun y => (xs.map fun x => w x y).sum).sum := by
  induction xs with
  | nil => simp [List.map_const', List.sum_replicate_nat]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, sum_add, ih]

private noncomputable def exterior {d : Nat} (N : Nat) (x : V d) :=
  (cube d N).filter fun y => decide (y ≠ x)

private theorem spin_sum_by_site {d q N : Nat} {x : V d} (hx : x ∈ cube d N)
    (z : Fin q) (F : (V d → Fin q) → Nat) :
    ((assignments (List.finRange q) (fun (_ : V d) => z) (cube d N)).map F).sum =
    ((assignments (List.finRange q) (fun (_ : V d) => z) (exterior N x)).map
      fun s => ((List.finRange q).map fun a => F (setAt x a s)).sum).sum := by
  have hn : (x :: exterior N x).Nodup :=
    List.nodup_cons.mpr ⟨by simp [exterior], (cubeNodup d N).filter _⟩
  have he (y : V d) : y ∈ x :: exterior N x ↔ y ∈ cube d N := by
    simp only [List.mem_cons, exterior, List.mem_filter, decide_eq_true_eq]
    by_cases h : y = x
    · simp [h, hx]
    · simp [h]
  have hp : (assignments (List.finRange q) (fun _ => z) (cube d N)).Perm
      (assignments (List.finRange q) (fun _ => z) (x :: exterior N x)) := by
    apply (List.perm_ext_iff_of_nodup (assignments_nodup (List.nodup_finRange q) (cubeNodup d N))
      (assignments_nodup (List.nodup_finRange q) hn)).mpr
    intro s
    simp only [mem_spins, he]
  rw [(hp.map F).sum_nat, assignments, sum_flatMap]
  simp only [List.map_map, Function.comp_def]
  exact sum_swap _ _ _

private noncomputable def zeroed {d q : Nat} (x : V d) (z : Fin q) (f : State d q) : State d q :=
  fun y => (setAt x z (fun v => (f v).1) y, fun _ => false)

private noncomputable def qualifying {d q : Nat} (x : V d) (z : Fin q) (H : State d q → Prop)
    (f : State d q) : Prop :=
  ¬Exceptional x f ∧ H (zeroed x z f)

private theorem exceptional_congr {d q : Nat} (x : V d) {f g : State d q}
    (h : ∀ y, (f y).1 = (g y).1) : Exceptional x f ↔ Exceptional x g := by
  simp only [Exceptional, h]

private theorem qualifying_congr {d q : Nat} (x : V d) (z : Fin q) (H : State d q → Prop)
    (f g : State d q) (h : ∀ y, (f y).1 = (g y).1) :
    qualifying x z H f ↔ qualifying x z H g := by
  have hz : zeroed x z f = zeroed x z g := by
    unfold zeroed
    rw [funext h]
  simp only [qualifying, exceptional_congr x h, hz]

private theorem exceptional_row {d q N : Nat} {x : V d} (hx : dist (zero d) x < N)
    (s : V d → Fin q) (a : Fin q) (z : Fin q) (hz : z.val = 0) :
    ¬Exceptional x (closedState N (setAt x a s)) ↔
      125*q*neighbourCount x s z ≤ 2*d*(125+q) := by
  have h (y : V d) (hy : y ∈ neighbours x) : wrap N y = y ∧ y ≠ x := by
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨wrapCube (step_mem hx i 1 (by decide)), step_ne x i 1 (by decide)⟩
    · exact ⟨wrapCube (step_mem hx i (-1) (by decide)), step_ne x i (-1) (by decide)⟩
  have hfilter : ((neighbours x).filter
      fun y => (closedState N (setAt x a s) y).1.val == 0) =
      (neighbours x).filter (fun y => s y == z) := by
    apply List.filter_congr
    intro y hy
    obtain ⟨hw, hne⟩ := h y hy
    simp only [closedState, hw, setAt_other hne]
    by_cases he : s y = z
    · simp [he, hz]
    · have hv : (s y).val ≠ 0 := fun h0 => he (Fin.ext (h0.trans hz.symm))
      exact (Bool.eq_false_iff.mpr (fun h => hv (beq_iff_eq.mp h))).trans
        (Bool.eq_false_iff.mpr (fun h => he (beq_iff_eq.mp h))).symm
  change ¬(2*d*(125+q) < 125*q*((neighbours x).filter
      fun y => (closedState N (setAt x a s) y).1.val == 0).length) ↔ _
  rw [hfilter, Nat.not_lt]
  rfl

private theorem qualifying_row {d q N : Nat} {x : V d} (hx : dist (zero d) x < N)
    (H : State d q → Prop)
    (hH : ∀ f g : State d q, (f x).1.val = 0 →
      (∀ y, dist (zero d) y ≤ N → y ≠ x → (f y).1 = (g y).1) → H f → H g)
    (s : V d → Fin q) (a : Fin q) (z : Fin q) (hz : z.val = 0) :
    qualifying x z H (closedState N (setAt x a s)) ↔
      125*q*neighbourCount x s z ≤ 2*d*(125+q) ∧ H (closedState N (setAt x z s)) := by
  unfold qualifying
  rw [exceptional_row hx s a z hz]
  have h1 : (zeroed x z (closedState N (setAt x a s)) x).1.val = 0 := by
    simpa only [zeroed, setAt_self] using hz
  have h2 : (closedState N (setAt x z s) x).1.val = 0 := by
    simpa only [closedState, wrapCube (cube_dist (Nat.le_of_lt hx)), setAt_self] using hz
  have h (y : V d) (hyN : dist (zero d) y ≤ N) (hy : y ≠ x) :
      (zeroed x z (closedState N (setAt x a s)) y).1 = (closedState N (setAt x z s) y).1 := by
    simp only [zeroed, closedState, setAt_other hy, wrapCube (cube_dist hyN)]
  exact and_congr_right (fun _ => ⟨hH _ _ h1 h, hH _ _ h2 (fun y hd hy => (h y hd hy).symm)⟩)

private theorem mass_partition {d q N : Nat} (t : Odds) (H A : State d q → Prop)
    (ha : ∀ f, A f → H f) :
    mass d q t N H = mass d q t N (fun f => H f ∧ ¬A f) + mass d q t N A := by
  unfold mass
  rw [← sum_add]
  congr 1
  apply List.map_congr_left
  intro f _
  by_cases h : A f
  · simp [h, ha f h]
  · simp [h]

private theorem sliced_rows {α : Type} {d q : Nat} (t : Odds) (xs : List α)
    (G : α → Prop) (n : α → Nat) (ns : α → List Nat) (w : α → Nat) (extra : Nat)
    (h : ∀ s, G s → (n s :: ns s).length = q ∧ (n s :: ns s).sum = 2*d ∧
      125*q*n s ≤ 2*d*(125+q)) :
    Sliced d q t
      ((xs.map fun s => if G s then w s * localWeight d t (n s) else 0).sum)
      (extra + (xs.map fun s => if G s then w s * (((n s :: ns s).map (localWeight d t)).sum)
         else 0).sum) := by
  induction xs with
  | nil => simpa using Sliced.empty (d := d) (q := q) (t := t) extra
  | cons s xs ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hg : G s
    · obtain ⟨hl, hs, ha⟩ := h s hg
      simp only [hg, ↓reduceIte]
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        using Sliced.add (ns s) (w s) ih hl hs ha
    · simpa [hg] using ih

private theorem colours_head {q : Nat} (z : Fin q) (hz : z.val = 0) :
    ∃ cs, List.finRange q = z :: cs := by
  cases q with
  | zero => exact Fin.elim0 z
  | succ q =>
    rw [List.finRange_succ]
    have h : z = 0 := Fin.ext hz
    exact ⟨_, by rw [h]⟩


private def zeroSlice {d q : Nat} (x : V d) (A : State d q → Prop) (f : State d q) : Prop :=
  A f ∧ (f x).1.val = 0

private def rowGood {d q : Nat} (N : Nat) (x : V d) (z : Fin q)
    (H : State d q → Prop) (s : V d → Fin q) : Prop :=
  125*q*neighbourCount x s z ≤ 2*d*(125+q) ∧ H (closedState N (setAt x z s))

/-- The periodic spin-bond mass admits the single-site rows of `Sliced`. -/
theorem siteLaw {d q N : Nat} (hq : 3 ≤ q) (t : Odds) (_hN : 0 < N) : SiteLaw d q t N := by
  intro x H hx hH
  have hq0 : 0 < q := by omega
  let z : Fin q := ⟨0, hq0⟩
  let A := qualifying x z H
  let E := zeroSlice x A
  let G := rowGood N x z H
  let W (s : V d → Fin q) := ((edges d N).map (spinFactor t N s)).prod
  let xs := assignments (List.finRange q) (fun (_ : V d) => z) (exterior N x)
  let w := exteriorWeight (q := q) (N := N) t x
  -- Qualifying exteriors admit all colours into H. The rest of H contributes extra mass.
  let extra := mass d q t N (fun f => H f ∧ ¬A f)
  obtain ⟨cs, hcs⟩ := colours_head z rfl
  have hcs0 : z ∉ cs := (List.nodup_cons.mp (hcs ▸ List.nodup_finRange q)).1
  let n := fun s => neighbourCount x s z
  let ns := fun s => cs.map (neighbourCount x s)
  have hrow (s : V d → Fin q) : (List.finRange q).map (neighbourCount x s) = n s :: ns s := by
    rw [hcs]
    rfl
  have hzero (f : State d q) : (zeroed x z f x).1.val = 0 := by
    change (setAt x z (fun y => (f y).1) x).val = 0
    rw [setAt_self]
  have hagree (f : State d q) (y : V d) (_ : dist (zero d) y ≤ N) (hy : y ≠ x) :
      (zeroed x z f y).1 = (f y).1 := setAt_other hy z (fun v => (f v).1)
  have hsub (f : State d q) (hf : A f) : H f := hH _ _ (hzero f) (hagree f) hf.2
  have heq : (fun f : State d q => ((f x).1.val = 0 ∧ ¬Exceptional x f) ∧ H f) = E := by
    funext f
    apply propext
    constructor
    · rintro ⟨⟨hf, hn⟩, hh⟩
      exact ⟨⟨hn, hH _ _ hf (fun y hd hy => (hagree f y hd hy).symm) hh⟩, hf⟩
    · intro he
      exact ⟨⟨he.2, he.1.1⟩, hsub f he.1⟩
  have hApply (s : V d → Fin q) (a : Fin q) :
      A (closedState N (setAt x a s)) ↔ G s :=
    qualifying_row hx H hH s a z rfl
  have hAt (s : V d → Fin q) (a : Fin q) :
      (closedState N (setAt x a s) x).1.val = 0 ↔ a = z := by
    simp only [closedState, wrapCube (cube_dist (Nat.le_of_lt hx)), setAt_self]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hW (s : V d → Fin q) (a : Fin q) : W (setAt x a s) = w s * localWeight d t (neighbourCount x s a) :=
    spin_product_at t hx s a
  have hnum : mass d q t N E =
      (xs.map fun s => if G s then w s * localWeight d t (n s) else 0).sum := by
    have he (f g : State d q) (h : ∀ y, (f y).1 = (g y).1) : E f ↔ E g := by
      simp only [E, zeroSlice, A, qualifying_congr x z H f g h, h x]
    rw [mass_spins hq0 t E he, spin_sum_by_site (cube_dist (Nat.le_of_lt hx)) z]
    change (xs.map fun s => ((List.finRange q).map fun a =>
      if E (closedState N (setAt x a s)) then W (setAt x a s) else 0).sum).sum = _
    congr 1
    apply List.map_congr_left
    intro s _
    simp only [E, zeroSlice, hApply, hAt, hW]
    rw [hcs, List.map_cons, List.sum_cons]
    simp only [and_true]
    have htail : (cs.map fun a => if G s ∧ a = z
        then w s * localWeight d t (neighbourCount x s a) else 0) = cs.map (fun _ => 0) := by
      apply List.map_congr_left
      intro a ha
      have hne : a ≠ z := fun h => hcs0 (h ▸ ha)
      simp [hne]
    simp only [htail, List.map_const', List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero, n]
  have hden : mass d q t N A =
      (xs.map fun s => if G s then w s * (((n s :: ns s).map (localWeight d t)).sum) else 0).sum := by
    rw [mass_spins hq0 t A (qualifying_congr x z H), spin_sum_by_site (cube_dist (Nat.le_of_lt hx)) z]
    change (xs.map fun s => ((List.finRange q).map fun a =>
      if A (closedState N (setAt x a s)) then W (setAt x a s) else 0).sum).sum = _
    congr 1
    apply List.map_congr_left
    intro s _
    simp only [hApply, hW]
    split
    · rw [sum_mul, ← hrow, List.map_map]
      rfl
    · simp [List.map_const', List.sum_replicate_nat]
  rw [heq, hnum, mass_partition t H A hsub, hden]
  apply sliced_rows t xs G n ns w extra
  intro s hg
  rw [← hrow]
  exact ⟨by simp, neighbourCounts_sum x s, hg.1⟩

#print axioms siteLaw

end Potts
