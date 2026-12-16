import OddCut
import Thermal
import TransferWorlds

/- Reflection in one coordinate of the odd periodic cell. -/
namespace Potts.Cut
open SliceFinite
variable {d N : Nat}

def tip (N : Nat) (e : Edge d) := wrap N (step e.1 e.2 1)

structure Mirror (d N : Nat) where
  m : V d → V d
  a : V d → Int
  mem : ∀ x ∈ cube d N, m x ∈ cube d N
  inv : ∀ x ∈ cube d N, m (m x) = x
  neg : ∀ x ∈ cube d N, a (m x) = -a x
  fix : ∀ x ∈ cube d N, a x = 0 → m x = x
  cross : ∀ e ∈ edges d N,
    (0 < a e.1 ∧ a (tip N e) < 0 ∨ a e.1 < 0 ∧ 0 < a (tip N e)) →
    0 < a e.1 ∧ m e.1 = tip N e
  flip : Edge d → Edge d
  perm : ((edges d N).map flip).Perm (edges d N)
  ends : ∀ e ∈ edges d N,
    ((flip e).1 = m e.1 ∧ tip N (flip e) = m (tip N e)) ∨
    ((flip e).1 = m (tip N e) ∧ tip N (flip e) = m e.1)

private theorem wrap_axis (N : Nat) (x : V d) (j : Fin d) :
    wrap N x j = axis N 0 (x j) := by
  simp [wrap, axis, Int.natCast_add, Int.natCast_mul]

private theorem axis_eq_iff_mod (N : Nat) (c x y : Int) :
    axis N c x = axis N c y ↔ (x - y) % (2 * (N : Int) + 1) = 0 := by
  let p := 2 * (N : Int) + 1
  have h := Int.emod_eq_emod_iff_emod_sub_eq_zero
    (m := x - c + N) (k := y - c + N) (n := p)
  rw [show x - c + N - (y - c + N) = x - y by omega] at h
  change (x - c + N) % p - N = (y - c + N) % p - N ↔ (x - y) % p = 0
  omega

private theorem cube_axis_ext (c : Int) {x y : V d}
    (hx : x ∈ cube d N) (hy : y ∈ cube d N)
    (h : ∀ j, axis N c (x j) = axis N c (y j)) : x = y := by
  funext j
  have h₀ := (axis_eq_iff_mod N 0 (x j) (y j)).mpr
    ((axis_eq_iff_mod N c (x j) (y j)).mp (h j))
  simpa only [← wrap_axis, wrapCube hx, wrapCube hy] using h₀

private def reflect (N : Nat) (i : Fin d) (c : Int) (x : V d) : V d :=
  wrap N (fun j => if i = j then 2 * c - x j else x j)

private theorem reflect_mem (N : Nat) (i : Fin d) (c : Int) (x : V d) :
    reflect N i c x ∈ cube d N :=
  Transfer.wrapMem N _

private theorem axis_reflect (N : Nat) (i j : Fin d) (c : Int) (x : V d) :
    axis N c (reflect N i c x j) =
      if i = j then -axis N c (x j) else axis N c (x j) := by
  unfold reflect
  rw [axis_wrap]
  by_cases h : i = j
  · simpa only [h, ite_true] using reflect_axis N c (x j)
  · simp only [h, ite_false]

private theorem reflect_inv (i : Fin d) (c : Int) {x : V d} (hx : x ∈ cube d N) :
    reflect N i c (reflect N i c x) = x := by
  apply cube_axis_ext c (reflect_mem N i c _) hx
  intro j
  by_cases h : i = j <;> simp only [axis_reflect, h, ite_true, ite_false, Int.neg_neg]

private theorem reflect_fix (i : Fin d) (c : Int) {x : V d} (hx : x ∈ cube d N)
    (hzero : axis N c (x i) = 0) : reflect N i c x = x := by
  apply cube_axis_ext c (reflect_mem N i c _) hx
  intro j
  by_cases h : i = j
  · subst j
    simp only [axis_reflect, ite_true, hzero, Int.neg_zero]
  · simp only [axis_reflect, h, ite_false]

private def advance (N : Nat) (u : Int) : Int :=
  if u = N then -(N : Int) else u + 1

private theorem advance_neg_advance {N : Nat} {u : Int}
    (hu : -(N : Int) ≤ u ∧ u ≤ N) : advance N (-advance N u) = -u := by
  unfold advance
  split <;> split <;> omega

private theorem tip_mem (N : Nat) (e : Edge d) : tip N e ∈ cube d N :=
  Transfer.wrapMem N _

private theorem axis_tip (N : Nat) (c : Int) (e : Edge d) (j : Fin d) :
    axis N c (tip N e j) =
      if e.2 = j then advance N (axis N c (e.1 j)) else axis N c (e.1 j) := by
  unfold tip
  rw [axis_wrap]
  by_cases h : e.2 = j
  · simp only [step, h, ite_true, next_axis, advance]
  · simp only [step, h, ite_false]

-- The reflected bond retains its coordinate direction. On the reflected
-- axis its starting vertex is the image of the old terminal vertex.
private def flipEdge (N : Nat) (i : Fin d) (c : Int) (e : Edge d) : Edge d :=
  (reflect N i c (if e.2 = i then tip N e else e.1), e.2)

private theorem flipEdge_mem (N : Nat) (i : Fin d) (c : Int) (e : Edge d) :
    flipEdge N i c e ∈ edges d N :=
  (mem_edges _).mpr (reflect_mem N i c _)

private theorem flipEdge_reversed (N : Nat) (i : Fin d) (c : Int) (e : Edge d)
    (h : e.2 = i) :
    (flipEdge N i c e).1 = reflect N i c (tip N e) ∧
    tip N (flipEdge N i c e) = reflect N i c e.1 := by
  have hf : flipEdge N i c e = (reflect N i c (tip N e), e.2) := by simp [flipEdge, h]
  refine ⟨congrArg Prod.fst hf, ?_⟩
  apply cube_axis_ext c (tip_mem N _) (reflect_mem N i c _)
  intro j
  rw [axis_tip, hf]
  simp only [axis_reflect, axis_tip]
  by_cases hj : i = j
  · simpa only [h, hj, ite_true] using advance_neg_advance (axis_range N c (e.1 j))
  · simp only [h, hj, ite_false]

private theorem flipEdge_forward (N : Nat) (i : Fin d) (c : Int) (e : Edge d)
    (h : e.2 ≠ i) :
    (flipEdge N i c e).1 = reflect N i c e.1 ∧
    tip N (flipEdge N i c e) = reflect N i c (tip N e) := by
  have hf : flipEdge N i c e = (reflect N i c e.1, e.2) := by simp [flipEdge, h]
  refine ⟨congrArg Prod.fst hf, ?_⟩
  apply cube_axis_ext c (tip_mem N _) (reflect_mem N i c _)
  intro j
  rw [axis_tip, hf]
  simp only [axis_reflect, axis_tip]
  by_cases hj : i = j
  · subst j
    simp only [h, ite_false, ite_true]
  · simp only [hj, ite_false]

private theorem flipEdge_inv (i : Fin d) (c : Int) {e : Edge d} (he : e ∈ edges d N) :
    flipEdge N i c (flipEdge N i c e) = e := by
  have hx := (mem_edges e).mp he
  apply Prod.ext
  · change reflect N i c
      (if e.2 = i then tip N (flipEdge N i c e) else (flipEdge N i c e).1) = e.1
    by_cases h : e.2 = i
    · rw [ite_eq_left h, (flipEdge_reversed N i c e h).2, reflect_inv i c hx]
    · rw [ite_eq_right h, (flipEdge_forward N i c e h).1, reflect_inv i c hx]
  · rfl

private theorem flipEdge_perm (N : Nat) (i : Fin d) (c : Int) :
    ((edges d N).map (flipEdge N i c)).Perm (edges d N) := by
  have hn := edges_nodup d N
  have hm : ((edges d N).map (flipEdge N i c)).Nodup := by
    change (List.map (flipEdge N i c) (edges d N)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hn
    intro e f he hf hne heq
    apply hne
    simpa only [flipEdge_inv i c he, flipEdge_inv i c hf] using
      congrArg (flipEdge N i c) heq
  apply (List.perm_ext_iff_of_nodup hm hn).mpr
  intro e
  constructor
  · intro he
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp he
    exact flipEdge_mem N i c f
  · intro he
    exact List.mem_map.mpr ⟨flipEdge N i c e, flipEdge_mem N i c e, flipEdge_inv i c he⟩

private def mirrorFor (N : Nat) (hN : 0 < N) (i : Fin d) (c : Int) : Mirror d N where
  m := reflect N i c
  a := fun x => axis N c (x i)
  mem x _ := reflect_mem N i c x
  inv _ hx := reflect_inv i c hx
  neg x _ := by simpa only [ite_true] using axis_reflect N i i c x
  fix _ hx := reflect_fix i c hx
  cross e _ h := by
    obtain ⟨hdir, hstart, htip⟩ := (crossing hN c e.1 i e.2).mp h
    constructor
    · change 0 < axis N c (e.1 i)
      omega
    · apply cube_axis_ext c (reflect_mem N i c _) (tip_mem N _)
      intro j
      by_cases hj : i = j
      · subst j
        change axis N c (reflect N i c e.1 i) = _
        simp only [axis_reflect, ite_true, hstart]
        exact htip.symm
      · simp only [axis_reflect, hj, ite_false, axis_tip, hdir]
  flip := flipEdge N i c
  perm := flipEdge_perm N i c
  ends e _ := by
    by_cases h : e.2 = i
    · exact Or.inr (flipEdge_reversed N i c e h)
    · exact Or.inl (flipEdge_forward N i c e h)

theorem mirror_exists (hN : 0 < N) (e : Edge d) (he : e ∈ edges d N) :
    ∃ M : Mirror d N, 0 < M.a e.1 ∧ M.a (tip N e) < 0 := by
  let c := wrap N e.1 e.2 - (N : Int)
  have hs : axis N c (e.1 e.2) = N := by
    dsimp only [c]
    rw [wrapCube ((mem_edges e).mp he)]
    exact opposite N _
  have ht : axis N c (tip N e e.2) = -(N : Int) := by
    simp only [axis_tip, ite_true, hs, advance]
  refine ⟨mirrorFor N hN e.2 c, ?_, ?_⟩
  · change 0 < axis N c (e.1 e.2)
    omega
  · change axis N c (tip N e e.2) < 0
    omega

#print axioms mirror_exists
end Potts.Cut
