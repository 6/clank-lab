/- Share the assignment enumeration with the arm lower bound. -/
/- Finite Potts estimates. -/
import SliceFinite

namespace Potts.SliceFinite
open scoped Classical

abbrev Edge (d : Nat) := V d × Fin d

def edges (d N : Nat) : List (Edge d) :=
  (cube d N).flatMap fun x => (List.finRange d).map fun i => (x, i)

@[simp] theorem mem_edges {d N : Nat} (e : Edge d) : e ∈ edges d N ↔ e.1 ∈ cube d N := by
  rcases e with ⟨x, i⟩
  simp [edges, List.mem_flatMap, List.mem_map]

theorem edges_nodup (d N : Nat) : (edges d N).Nodup := by
  change (edges d N).Pairwise (· ≠ ·)
  rw [edges, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro x _
    rw [List.pairwise_map]
    exact (List.nodup_finRange d).imp (fun h e => h (congrArg Prod.snd e))
  · apply (cubeNodup d N).imp
    intro x y h e he e' he' hEq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he'
    exact h (congrArg Prod.fst hEq)

private theorem bool_vectors (d : Nat) :
    (vectors [true, false] d).Nodup ∧ ∀ b, b ∈ vectors [true, false] d := by
  induction d with
  | zero =>
    refine ⟨by simp [vectors], fun b => ?_⟩
    simpa [vectors] using (show b = fun i => Fin.elim0 i from funext (fun i => Fin.elim0 i))
  | succ d ih =>
    constructor
    · change (vectors [true, false] (d + 1)).Pairwise (· ≠ ·)
      rw [vectors, List.pairwise_flatMap]
      refine ⟨?_, ?_⟩
      · intro a _
        rw [List.pairwise_map]
        apply ih.1.imp
        intro f g hfg heq
        apply hfg
        funext i
        simpa only [Fin.cases_succ] using congrFun heq i.succ
      · have hn : ([true, false] : List Bool).Nodup := by decide
        apply hn.imp
        intro a b hab f hf g hg heq
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
        exact hab (by simpa only [Fin.cases_zero] using congrFun heq 0)
    · intro b
      rw [vectors, List.mem_flatMap]
      refine ⟨b 0, by cases b 0 <;> simp, List.mem_map.mpr ⟨fun i => b i.succ, ih.2 _, ?_⟩⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

def marks (d q : Nat) : List (Mark d q) :=
  (List.finRange q).flatMap fun a => (vectors [true, false] d).map fun b => (a, b)

theorem marks_nodup (d q : Nat) : (marks d q).Nodup := by
  change (marks d q).Pairwise (· ≠ ·)
  rw [marks, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro a _
    rw [List.pairwise_map]
    exact (bool_vectors d).1.imp (fun h e => h (congrArg Prod.snd e))
  · apply (List.nodup_finRange q).imp
    intro a b hab f hf g hg heq
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
    exact hab (congrArg Prod.fst heq)

theorem mem_marks {d q : Nat} (a : Mark d q) : a ∈ marks d q := by
  rw [marks, List.mem_flatMap]
  exact ⟨a.1, List.mem_finRange _, List.mem_map.mpr ⟨a.2, (bool_vectors d).2 _, rfl⟩⟩

theorem fields_eq {d q : Nat} (vs : List (Mark d q)) (base : State d q) (xs : List (V d)) :
    fields vs base xs = assignments vs base xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [fields, assignments, ih]
    congr 1
    funext a
    congr 1
    funext f y
    have h : (List.finRange d).all (fun i => y i == x i) = true ↔ y = x := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
      exact ⟨funext, fun h i => congrFun h i⟩
    simp only [setAt, h]

private def combine {d q : Nat} (s : V d → Fin q) (b : Edge d → Bool) : State d q :=
  fun x => (s x, fun i => b (x, i))

private theorem combine_spin {d q : Nat} {s s' : V d → Fin q} {b b' : Edge d → Bool}
    (h : combine s b = combine s' b') : s = s' :=
  funext fun x => congrArg Prod.fst (congrFun h x)

private theorem combine_bits {d q : Nat} {s s' : V d → Fin q} {b b' : Edge d → Bool}
    (h : combine s b = combine s' b') : b = b' := by
  funext e
  exact congrFun (congrArg Prod.snd (congrFun h e.1)) e.2

private noncomputable def bitAssignments (d N : Nat) :=
  assignments [true, false] (fun _ => false) (edges d N)

private theorem mem_bits {d N : Nat} {b : Edge d → Bool} :
    b ∈ bitAssignments d N ↔ ∀ e, e.1 ∉ cube d N → b e = false := by
  unfold bitAssignments
  rw [mem_assignments (by intro b; cases b <;> simp)]
  simp only [mem_edges]

theorem mem_spins {d q : Nat} (a : Fin q) {s : V d → Fin q} {xs : List (V d)} :
    s ∈ assignments (List.finRange q) (fun _ => a) xs ↔ ∀ x, x ∉ xs → s x = a :=
  mem_assignments List.mem_finRange

private theorem separated_enum {d q N : Nat} (a : Fin q) :
    (fields (marks d q) (fun _ => (a, fun _ => false)) (cube d N)).Perm
      ((assignments (List.finRange q) (fun _ => a) (cube d N)).flatMap
        fun s => (bitAssignments d N).map (combine s)) := by
  rw [fields_eq]
  have hb : (bitAssignments d N).Nodup :=
    assignments_nodup (by decide) (edges_nodup d N)
  have hpair :
      ((assignments (List.finRange q) (fun _ => a) (cube d N)).flatMap
        fun s => (bitAssignments d N).map (combine s)).Nodup := by
    change (List.flatMap _ _).Pairwise (· ≠ ·)
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro s _
      rw [List.pairwise_map]
      exact hb.imp (fun h e => h (combine_bits e))
    · apply (assignments_nodup (base := fun (_ : V d) => a) (List.nodup_finRange q)
        (cubeNodup d N)).imp
      intro s s' h f hf g hg e
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨b', _, rfl⟩ := List.mem_map.mp hg
      exact h (combine_spin e)
  apply (List.perm_ext_iff_of_nodup (assignments_nodup (marks_nodup d q) (cubeNodup d N)) hpair).mpr
  intro f
  rw [mem_assignments mem_marks, List.mem_flatMap]
  constructor
  · intro h
    refine ⟨fun x => (f x).1, (mem_spins a).mpr ?_, List.mem_map.mpr ⟨fun e => (f e.1).2 e.2, mem_bits.mpr ?_, rfl⟩⟩
    · intro x hx
      rw [h x hx]
    · intro e he
      rw [h e.1 he]
  · rintro ⟨s, hs, hf⟩ x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
    have he (i : Fin d) : b (x, i) = false := mem_bits.mp hb (x, i) hx
    simp [combine, (mem_spins a).mp hs x hx, he]

def closedState {d q : Nat} (N : Nat) (s : V d → Fin q) : State d q :=
  fun x => (s (wrap N x), fun _ => false)

private def bitFactor {d q : Nat} (t : Odds) (N : Nat) (s : V d → Fin q)
    (e : Edge d) (b : Bool) : Nat :=
  if b then
    if s e.1 = s (wrap N (step e.1 e.2 1)) then t.u else 0
  else t.v

def spinFactor {d q : Nat} (t : Odds) (N : Nat) (s : V d → Fin q) (e : Edge d) : Nat :=
  if s e.1 = s (wrap N (step e.1 e.2 1)) then t.u + t.v else t.v

private theorem weight_combine {d q N : Nat} (t : Odds) (s : V d → Fin q) (b : Edge d → Bool) :
    weight t N (fun x => combine s b (wrap N x)) =
      ((edges d N).map fun e => bitFactor t N s e (b e)).prod := by
  rw [edges, prod_flatMap]
  unfold weight
  congr 1
  apply List.map_congr_left
  intro x hx
  simp [combine, bitFactor, wrapCube hx, List.map_map, Function.comp_def]

private theorem marginal {d q N : Nat} (t : Odds) (s : V d → Fin q) :
    ((bitAssignments d N).map fun b => weight t N (fun x => combine s b (wrap N x))).sum =
      ((edges d N).map (spinFactor t N s)).prod := by
  simp only [weight_combine, bitAssignments]
  rw [sum_prod_assignments (edges_nodup d N)]
  congr 1
  apply List.map_congr_left
  intro e _
  by_cases h : s e.1 = s (wrap N (step e.1 e.2 1)) <;> simp [bitFactor, spinFactor, h]

/-- For a spin event, summing the stored bond bits gives one factor per edge. -/
theorem mass_spins {d q N : Nat} (hq : 0 < q) (t : Odds) (H : State d q → Prop)
    (hH : ∀ f g, (∀ x, (f x).1 = (g x).1) → (H f ↔ H g)) :
    mass d q t N H =
      ((assignments (List.finRange q) (fun (_ : V d) => (⟨0, hq⟩ : Fin q)) (cube d N)).map
        fun s => if H (closedState N s) then ((edges d N).map (spinFactor t N s)).prod else 0).sum := by
  unfold mass worlds
  rw [dite_eq_left hq]
  let a : Fin q := ⟨0, hq⟩
  let W (f : State d q) := if H f then weight t N f else 0
  change (((fields (marks d q) (fun _ => (a, fun _ => false)) (cube d N)).map
    (fun f x => f (wrap N x))).map W).sum = _
  rw [((separated_enum (d := d) (N := N) a).map
    (fun (f : State d q) (x : V d) => f (wrap N x))).map W |>.sum_nat]
  rw [List.map_map, sum_flatMap]
  congr 1
  apply List.map_congr_left
  intro s _
  simp only [List.map_map, Function.comp_def, W]
  have hh (b : Edge d → Bool) : H (fun x => combine s b (wrap N x)) ↔ H (closedState N s) :=
    hH _ _ (fun _ => rfl)
  simp only [hh]
  split
  · exact marginal t s
  · simp [List.map_const', List.sum_replicate_nat]

end Potts.SliceFinite
