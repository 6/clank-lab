import SliceMass

namespace Potts
open SliceFinite
open scoped Classical

private theorem vectors_mem_iff {α : Type} {values : List α} {n : Nat} {x : Fin n → α} :
    x ∈ vectors values n ↔ ∀ j, x j ∈ values := by
  induction n with
  | zero =>
    have hx : x = fun j => Fin.elim0 j := funext (fun j => Fin.elim0 j)
    simp [vectors, hx]
  | succ n ih =>
    rw [vectors, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, h⟩ j
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
      exact Fin.cases ha (fun k => ih.mp hf k) j
    · intro h
      refine ⟨x 0, h 0, List.mem_map.mpr ⟨fun j => x j.succ, ih.mpr (fun j => h j.succ), ?_⟩⟩
      exact funext (fun j => Fin.cases rfl (fun _ => rfl) j)

private theorem cube_bounds {d N : Nat} {x : V d} :
    x ∈ cube d N ↔ ∀ j, -(N : Int) ≤ x j ∧ x j ≤ N := by
  rw [cube, vectors_mem_iff]
  constructor
  · intro h j
    obtain ⟨k, hk, he⟩ := List.mem_map.mp (h j)
    have := List.mem_range.mp hk
    omega
  · intro h j
    have hj := h j
    have hk : ((x j + N).toNat : Int) = x j + N := Int.toNat_of_nonneg (by omega)
    exact List.mem_map.mpr ⟨(x j + N).toNat, List.mem_range.mpr (by omega), by omega⟩

private theorem cube_subset {d r N : Nat} (h : r ≤ N) {x : V d} (hx : x ∈ cube d r) :
    x ∈ cube d N := cube_bounds.mpr fun j => by have := cube_bounds.mp hx j; omega

private def axis {d : Nat} (i : Fin d) (n : Nat) : V d := fun j => if i = j then n else 0

private theorem axis_coord {d : Nat} (i : Fin d) (n : Nat) : axis i n i = n := by
  simp [axis]

private theorem axis_zero {d : Nat} (i : Fin d) : axis i 0 = zero d := by
  funext j
  simp [axis, zero]

private theorem axis_succ {d : Nat} (i : Fin d) (n : Nat) :
    step (axis i n) i 1 = axis i (n+1) := by
  funext j
  by_cases h : i = j <;> simp [step, axis, h, Int.natCast_add]

private theorem axis_mem {d r n : Nat} (i : Fin d) (h : n ≤ r) : axis i n ∈ cube d (r+1) := by
  apply cube_bounds.mpr
  intro j
  by_cases h' : i = j <;> simp only [axis, h', ↓reduceIte, Int.natCast_succ] <;> omega

private theorem axis_back_mem {d r n : Nat} (i j : Fin d) (h : n ≤ r) :
    step (axis i n) j (-1) ∈ cube d (r+1) := by
  apply cube_bounds.mpr
  intro k
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp only [step, axis, hi, hj, ↓reduceIte, Int.natCast_succ] <;> omega

private theorem dist_axis {d : Nat} (i : Fin d) (n : Nat) : dist (zero d) (axis i n) = n := by
  have hmem := List.mem_finRange i
  have hn := List.nodup_finRange d
  obtain ⟨xs, ys, hxy⟩ := List.append_of_mem hmem
  have hnone (j : Fin d) (h : j ∈ xs ++ ys) : i ≠ j := by
    intro he
    subst j
    rw [hxy, List.nodup_append] at hn
    rcases List.mem_append.mp h with hx | hy
    · exact hn.2.2 i hx i (by simp) rfl
    · exact (List.nodup_cons.mp hn.2.1).1 hy
  have hzero (zs : List (Fin d)) (hz : ∀ j ∈ zs, i ≠ j) :
      (zs.map fun j => (zero d j - axis i n j).natAbs).sum = 0 := by
    have he : (zs.map fun j => (zero d j - axis i n j).natAbs) = zs.map (fun _ => 0) := by
      apply List.map_congr_left
      intro j hj
      simp [zero, axis, hz j hj]
    simp [he, List.map_const', List.sum_replicate_nat]
  unfold dist
  rw [hxy, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    hzero xs (fun j hj => hnone j (List.mem_append_left _ hj)),
    hzero ys (fun j hj => hnone j (List.mem_append_right _ hj))]
  simp [zero, axis]

private theorem wrap_back {d : Nat} (N : Nat) (x : V d) (i : Fin d) :
    wrap N (step (wrap N (step x i 1)) i (-1)) = wrap N x := by
  funext j
  by_cases h : i = j
  · simp only [wrap, step, h, ↓reduceIte]
    generalize hm : ((2 * N + 1 : Nat) : Int) = m
    have he (z : Int) : z - N + -1 + N = z + -1 := by omega
    rw [he, Int.emod_add_emod, show x j + 1 + N + -1 = x j + N by omega]
  · simp [wrap, step, h]

private def onAxis {d : Nat} (i : Fin d) (r : Nat) (x : V d) : Prop :=
  ∃ n ≤ r, x = axis i n

private theorem axis_in_cube {d r : Nat} {i : Fin d} {x : V d} (h : onAxis i r x) :
    x ∈ cube d (r+1) := by
  obtain ⟨n, hn, rfl⟩ := h
  exact axis_mem i hn

private theorem outside_target {d r N : Nat} {i j : Fin d} {x : V d}
    (hN : r+1 ≤ N) (hx : x ∈ cube d N) (ho : x ∉ cube d (r+1)) :
    ¬ onAxis i r (wrap N (step x j 1)) := by
  rintro ⟨n, hn, he⟩
  have hb := axis_back_mem i j hn
  have hw := wrap_back N x j
  rw [he, wrapCube (cube_subset hN hb), wrapCube hx] at hw
  exact ho (hw ▸ hb)

private theorem assignments_length {α β : Type} (vs : List β) (b : α → β) (keys : List α) :
    (assignments vs b keys).length = vs.length ^ keys.length := by
  induction keys with
  | nil => simp [assignments]
  | cons x xs ih =>
    simp [assignments, List.length_flatMap, ih, List.map_const', List.sum_replicate_nat,
      Nat.pow_succ, Nat.mul_comm]

private theorem group_assignments {α β : Type} {vs : List β} (hv : vs.Nodup)
    (hall : ∀ a, a ∈ vs) (b : α → β) {full inside outside : List α}
    (hn : full.Nodup) (hp : (inside ++ outside).Perm full) :
    (assignments vs b full).Perm ((assignments vs b outside).flatMap fun f => assignments vs f inside) := by
  obtain ⟨hin, hout, hdis⟩ := List.nodup_append.mp (hp.nodup_iff.mpr hn)
  have hnodup : ((assignments vs b outside).flatMap fun f => assignments vs f inside).Nodup := by
    change (List.flatMap _ _).Pairwise (· ≠ ·)
    rw [List.pairwise_flatMap]
    refine ⟨fun f _ => assignments_nodup hv hin, ?_⟩
    apply (assignments_nodup (base := b) hv hout).imp_of_mem
    intro f g hf hg hne u hu v h_v he
    subst v
    apply hne
    funext x
    by_cases hx : x ∈ inside
    · have ho : x ∉ outside := fun h => hdis x hx x h rfl
      exact (agreesOff hf ho).trans (agreesOff hg ho).symm
    · exact (agreesOff hu hx).symm.trans (agreesOff h_v hx)
  apply (List.perm_ext_iff_of_nodup (assignments_nodup hv hn) hnodup).mpr
  intro f
  rw [mem_assignments hall, List.mem_flatMap]
  constructor
  · intro hf
    let g : α → β := fun x => if x ∈ outside then f x else b x
    refine ⟨g, (mem_assignments hall).mpr (fun x hx => by simp [g, hx]),
      (mem_assignments hall).mpr ?_⟩
    intro x hx
    by_cases ho : x ∈ outside
    · simp [g, ho]
    · have ha : x ∉ full := fun h => (List.mem_append.mp (hp.mem_iff.mpr h)).elim hx ho
      simpa [g, ho] using hf x ha
  · rintro ⟨g, hg, hf⟩ x hx
    have ha : x ∉ inside ++ outside := fun h => hx (hp.mem_iff.mp h)
    exact (agreesOff hf (fun h => ha (List.mem_append_left _ h))).trans
      (agreesOff hg (fun h => ha (List.mem_append_right _ h)))

private theorem sum_map_le {α : Type} (xs : List α) {w v : α → Nat}
    (h : ∀ x ∈ xs, w x ≤ v x) : (xs.map w).sum ≤ (xs.map v).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem prod_le_pow {α : Type} (xs : List α) {w : α → Nat} {c : Nat}
    (h : ∀ x ∈ xs, w x ≤ c) : (xs.map w).prod ≤ c ^ xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (c ^ as.length)]
    exact Nat.mul_le_mul (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem le_sum_map {α : Type} {xs : List α} (w : α → Nat) {x : α} (h : x ∈ xs) :
    w x ≤ (xs.map w).sum := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem h
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

-- Each site that can store an edge into the axis segment lies in the small cube.
-- Clear its outgoing bits except for the prescribed path, and retain off-path spins.
private noncomputable def patch {d q : Nat} (a : Fin q) (i : Fin d) (r : Nat) (f : State d q) :
    State d q := fun x =>
  if x ∈ cube d (r+1) then
    (if onAxis i r x then a else (f x).1,
      fun j => decide (j = i ∧ ∃ n < r, x = axis i n))
  else f x

private theorem patch_color {d q r : Nat} (a : Fin q) (i : Fin d) (f : State d q) (x : V d) :
    (patch a i r f x).1 = if onAxis i r x then a else (f x).1 := by
  by_cases hx : x ∈ cube d (r+1)
  · simp [patch, hx]
  · have ho : ¬onAxis i r x := fun h => hx (axis_in_cube h)
    simp [patch, hx, ho]

private theorem patch_axis_bit {d q r n N : Nat} (a : Fin q) (i : Fin d) (f : State d q)
    (hN : r+1 ≤ N) (hn : n < r) : (patch a i r f (wrap N (axis i n))).2 i = true := by
  have hx := axis_mem i (Nat.le_of_lt hn)
  rw [wrapCube (cube_subset hN hx)]
  simp [patch, hx, show ∃ k < r, axis i n = axis i k from ⟨n, hn, rfl⟩]

private theorem patch_cross {d q r N : Nat} (a : Fin q) (i : Fin d) (f : State d q)
    (hN : r+1 ≤ N) :
    ∃ y, Path (fun x => patch a i r f (wrap N x)) (zero d) y ∧ dist (zero d) y = r := by
  refine ⟨axis i r, ?_, dist_axis i r⟩
  have hp (n : Nat) (hn : n ≤ r) : Path (fun x => patch a i r f (wrap N x)) (zero d) (axis i n) := by
    induction n with
    | zero => rw [axis_zero]; exact Path.start
    | succ n ih =>
      rw [← axis_succ]
      exact Path.forward i (ih (by omega)) (patch_axis_bit a i f hN (by omega))
  exact hp r (Nat.le_refl _)

private def bondFactor {d q : Nat} (t : Odds) (N : Nat) (f : State d q) (x : V d) (j : Fin d) : Nat :=
  if (f x).2 j then
    if (f x).1 = (f (wrap N (step x j 1))).1 then t.u else 0
  else t.v

private def siteFactor {d q : Nat} (t : Odds) (N : Nat) (f : State d q) (x : V d) : Nat :=
  ((List.finRange d).map (bondFactor t N f x)).prod

private theorem weight_product {d q N : Nat} (t : Odds) (f : State d q) :
    weight t N (fun x => f (wrap N x)) = ((cube d N).map (siteFactor t N f)).prod := by
  unfold weight
  congr 1
  apply List.map_congr_left
  intro x hx
  simp only [siteFactor, wrapCube hx]
  rfl

private theorem bondFactor_le {d q : Nat} (t : Odds) (N : Nat) (f : State d q) (x : V d) (j : Fin d) :
    bondFactor t N f x j ≤ t.u + t.v := by
  unfold bondFactor
  split
  · split <;> omega
  · exact Nat.le_add_left _ _

private theorem patch_bond_pos {d q r N : Nat} (t : Odds) (a : Fin q) (i : Fin d) (f : State d q)
    (hN : r+1 ≤ N) {x : V d} (hx : x ∈ cube d (r+1)) (j : Fin d) :
    0 < bondFactor t N (patch a i r f) x j := by
  unfold bondFactor
  split
  next hopen =>
    have hj : j = i ∧ ∃ n < r, x = axis i n := by simpa [patch, hx] using hopen
    obtain ⟨rfl, n, hn, rfl⟩ := hj
    rw [axis_succ, wrapCube (cube_subset hN (axis_mem j hn))]
    have h₁ : onAxis j r (axis j n) := ⟨n, Nat.le_of_lt hn, rfl⟩
    have h₂ : onAxis j r (axis j (n+1)) := ⟨n+1, hn, rfl⟩
    simp [patch_color, h₁, h₂, t.hu]
  next => exact t.hv

private theorem patch_weight {d q r N : Nat} (t : Odds) (a : Fin q) (i : Fin d) (f : State d q)
    (hN : r+1 ≤ N) {outside : List (V d)} (hp : (cube d (r+1) ++ outside).Perm (cube d N)) :
    weight t N (fun x => f (wrap N x)) ≤
      ((t.u+t.v)^d) ^ (cube d (r+1)).length * weight t N (fun x => patch a i r f (wrap N x)) := by
  have nagree (x : V d) (hx : x ∈ outside) : siteFactor t N f x = siteFactor t N (patch a i r f) x := by
    have hxo : x ∉ cube d (r+1) := fun h => (List.nodup_append.mp
      (hp.nodup_iff.mpr (cubeNodup d N))).2.2 x h x hx rfl
    have hc : x ∈ cube d N := hp.mem_iff.mp (List.mem_append_right _ hx)
    unfold siteFactor
    congr 1
    apply List.map_congr_left
    intro j _
    have ht := outside_target (i := i) (j := j) hN hc hxo
    simp [bondFactor, show patch a i r f x = f x by simp [patch, hxo], patch_color, ht]
  have houter : (outside.map (siteFactor t N f)).prod =
      (outside.map (siteFactor t N (patch a i r f))).prod := by
    rw [List.map_congr_left nagree]
  have hupper (x : V d) : siteFactor t N f x ≤ (t.u+t.v)^d := by
    simpa [siteFactor] using prod_le_pow (List.finRange d) (fun j _ => bondFactor_le t N f x j)
  have hlocal := prod_le_pow (cube d (r+1)) (fun x _ => hupper x)
  have hpos : 1 ≤ ((cube d (r+1)).map (siteFactor t N (patch a i r f))).prod := by
    apply List.prod_pos_iff_forall_pos_nat.mpr
    intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    apply List.prod_pos_iff_forall_pos_nat.mpr
    intro v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    exact patch_bond_pos t a i f hN hx j
  rw [weight_product, weight_product, ← (hp.map (siteFactor t N f)).prod_nat,
    ← (hp.map (siteFactor t N (patch a i r f))).prod_nat]
  simp only [List.map_append, List.prod_append, houter]
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans hlocal (Nat.le_mul_of_pos_right _ hpos))

/-- The cost of forcing an axis crossing is bounded uniformly in the torus size. -/
theorem crossLower {d q : Nat} (hd : 0 < d) (hq : 0 < q) (t : Odds) (r : Nat) :
    ∃ D M : Nat, ∀ N ≥ M, mass d q t N (fun _ => True) ≤
      D * mass d q t N (fun f => ∃ y, Path f (zero d) y ∧ dist (zero d) y = r) := by
  let inside := cube d (r+1)
  let a : Fin q := ⟨0, hq⟩
  let i : Fin d := ⟨0, hd⟩
  let base : State d q := fun _ => (a, fun _ => false)
  let B := ((t.u+t.v)^d) ^ inside.length
  let D := (marks d q).length ^ inside.length * B
  refine ⟨D, r+1, fun N hN => ?_⟩
  let outside := (cube d N).filter (fun x => decide (x ∉ inside))
  have hp : (inside ++ outside).Perm (cube d N) := by
    have hin {x : V d} (hx : x ∈ inside) : x ∈ cube d N := cube_subset hN hx
    have hno : (inside ++ outside).Nodup := List.nodup_append.mpr
      ⟨cubeNodup d _, (cubeNodup d N).filter _, fun x hx y hy he => by
        subst y
        exact (of_decide_eq_true (List.mem_filter.mp hy).2) hx⟩
    apply (List.perm_ext_iff_of_nodup hno (cubeNodup d N)).mpr
    intro x
    simp only [outside, List.mem_append, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.elim hin And.left, fun h => by by_cases hx : x ∈ inside <;> simp [hx, h]⟩
  have hgroup := group_assignments (marks_nodup d q) mem_marks base (cubeNodup d N) hp
  let W (f : State d q) := weight t N (fun x => f (wrap N x))
  let H (f : State d q) := ∃ y, Path (fun x => f (wrap N x)) (zero d) y ∧ dist (zero d) y = r
  let G (f : State d q) := if H f then W f else 0
  unfold mass worlds
  rw [dite_eq_left hq]
  simp only [fields_eq, List.map_map, Function.comp_def, ↓reduceIte]
  change ((assignments (marks d q) base (cube d N)).map W).sum ≤
    D * ((assignments (marks d q) base (cube d N)).map G).sum
  rw [(hgroup.map W).sum_nat, (hgroup.map G).sum_nat, sum_flatMap, sum_flatMap, ← sum_mul]
  apply sum_map_le
  intro g _
  let row := assignments (marks d q) g inside
  change (row.map W).sum ≤ D * (row.map G).sum
  -- The patched world is in the same row, so its weight is bounded by the row hit mass.
  have hw (f : State d q) (hf : f ∈ row) : W f ≤ B * (row.map G).sum := by
    have hm : patch a i r f ∈ row := (mem_assignments mem_marks).mpr fun x hx => by
      change x ∉ cube d (r+1) at hx
      simpa [patch, hx] using agreesOff hf hx
    have he : H (patch a i r f) := patch_cross a i f hN
    have hle : W (patch a i r f) ≤ (row.map G).sum := by
      simpa only [G, he, ↓reduceIte] using le_sum_map G hm
    exact Nat.le_trans (patch_weight t a i f hN hp) (Nat.mul_le_mul_left B hle)
  calc
    (row.map W).sum ≤ (row.map fun _ => B * (row.map G).sum).sum := sum_map_le row hw
    _ = D * (row.map G).sum := by
      simp [List.map_const', List.sum_replicate_nat, row, assignments_length, D, Nat.mul_assoc]

#print axioms crossLower
end Potts
