import Pin

namespace Potts.FK
open Potts.Transfer
open scoped Classical

variable {d q N : Nat}

def pattern (ps : List (V d)) (ξ : V d → Fin q) (f : State d q) :=
  ∀ x ∈ ps, (f x).1 = ξ x

private def prescribed (entries : List (V d × Fin q)) (f : State d q) : Prop :=
  ∀ p ∈ entries, (f p.1).1 = p.2

private noncomputable def prescribedColours (N : Nat) (entries : List (V d × Fin q))
    (c : Vertex d N → Fin q) : Prop :=
  ∀ p ∈ entries, c (vertexIndex N p.1) = p.2

private def feasible (N : Nat) (entries : List (V d × Fin q)) (b : Edge d → Bool) : Prop :=
  ∃ c, prescribedColours N entries c ∧ compatible (edgeKeys d N) b c

private theorem colour_sub_add (a b : Fin q) : a - b + b = a := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_sub, Nat.mod_add_mod]
  have h : q - b.val + a.val + b.val = q + a.val := by omega
  rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]

private theorem colour_add_sub (a b : Fin q) : a + b - b = a := by
  apply Fin.ext
  rw [Fin.val_sub, Fin.val_add, Nat.add_mod_mod]
  have h : q - b.val + (a.val + b.val) = q + a.val := by omega
  rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]

private theorem compatible_map₂ {b : Edge d → Bool} {c c₀ : Vertex d N → Fin q}
    (hc : compatible (edgeKeys d N) b c) (h₀ : compatible (edgeKeys d N) b c₀)
    (op : Fin q → Fin q → Fin q) :
    compatible (edgeKeys d N) b (fun i => op (c i) (c₀ i)) := by
  intro e he hb
  dsimp only
  rw [hc e he hb, h₀ e he hb]

/-- A compatible witness supplies a translation on every open component. -/
private theorem prescribed_multiplicity (hq : 0 < q) (entries : List (V d × Fin q))
    (b : Edge d → Bool) :
    spinMultiplicity b (prescribedColours N entries) =
      if feasible N entries b then spinMultiplicity b (fixes (q := q) N (entries.map Prod.fst)) else 0 := by
  by_cases h : feasible N entries b
  · rw [ite_eq_left h]
    obtain ⟨c₀, hp₀, hb₀⟩ := h
    letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
    let subtract (c : Vertex d N → Fin q) : Vertex d N → Fin q := fun i => c i - c₀ i
    let add (c : Vertex d N → Fin q) : Vertex d N → Fin q := fun i => c i + c₀ i
    have leftInverse (c : Vertex d N → Fin q) : add (subtract c) = c :=
      funext fun i => colour_sub_add (c i) (c₀ i)
    have rightInverse (c : Vertex d N → Fin q) : subtract (add c) = c :=
      funext fun i => colour_add_sub (c i) (c₀ i)
    let cs := vectors (List.finRange q) (cube d N).length
    let assigned := cs.filter fun c =>
      decide (prescribedColours N entries c ∧ compatible (edgeKeys d N) b c)
    let zeroed := cs.filter fun c =>
      decide (fixes N (entries.map Prod.fst) c ∧ compatible (edgeKeys d N) b c)
    have allColours (c : Vertex d N → Fin q) : c ∈ cs :=
      vectorsMem _ (fun _ => List.mem_finRange _)
    have distinct : cs.Nodup := vectorsNodup (List.nodup_finRange q) _
    have assignedMem (c : Vertex d N → Fin q) :
        c ∈ assigned ↔ prescribedColours N entries c ∧ compatible (edgeKeys d N) b c := by
      simp [assigned, allColours c]
    have zeroedMem (c : Vertex d N → Fin q) :
        c ∈ zeroed ↔ fixes N (entries.map Prod.fst) c ∧ compatible (edgeKeys d N) b c := by
      simp [zeroed, allColours c]
    have distinctAssigned : (assigned.map subtract).Nodup := by
      have hs : assigned.Nodup := List.Nodup.sublist List.filter_sublist distinct
      exact List.Pairwise.map subtract (fun {f g} hne eq =>
        hne ((leftInverse f).symm.trans ((congrArg add eq).trans (leftInverse g)))) hs
    have distinctZeroed : zeroed.Nodup := List.Nodup.sublist List.filter_sublist distinct
    have perm : (assigned.map subtract).Perm zeroed := by
      apply (List.perm_ext_iff_of_nodup distinctAssigned distinctZeroed).mpr
      intro c
      rw [List.mem_map, zeroedMem]
      constructor
      · rintro ⟨f, hf, rfl⟩
        obtain ⟨hp, hb⟩ := (assignedMem f).mp hf
        refine ⟨?_, compatible_map₂ hb hb₀ (· - ·)⟩
        intro x hx
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hx
        change (f (vertexIndex N p.1) - c₀ (vertexIndex N p.1)).val = 0
        rw [hp p hp', hp₀ p hp', Fin.sub_self, Fin.val_zero]
      · rintro ⟨hp, hb⟩
        refine ⟨add c, (assignedMem _).mpr ⟨?_, compatible_map₂ hb hb₀ (· + ·)⟩, rightInverse c⟩
        intro p hp'
        have hz : c (vertexIndex N p.1) = 0 :=
          Fin.val_eq_zero_iff.mp (hp _ (List.mem_map.mpr ⟨p, hp', rfl⟩))
        change c (vertexIndex N p.1) + c₀ (vertexIndex N p.1) = p.2
        rw [hz, Fin.zero_add, hp₀ p hp']
    change assigned.length = zeroed.length
    simpa only [List.length_map] using perm.length_eq
  · rw [ite_eq_right h]
    unfold spinMultiplicity
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro c _ hc
    exact h ⟨c, of_decide_eq_true hc⟩

private theorem prescribed_mass (hq : 0 < q) (t : Odds) (entries : List (V d × Fin q)) :
    mass d q t N (prescribed entries) =
      total (edgeKeys d N)
        (onEvent (law q N t (entries.map Prod.fst)) (feasible N entries)) := by
  have he := massJoint (d := d) (N := N) hq t _ (configs_nodup (edgeKeysNodup d N))
    (fun _ => mem_configs) (fun _ => True) (prescribedColours N entries) (prescribed entries)
    (by intro b _ c; rw [true_and]; rfl)
  simp only [↓reduceIte] at he
  rw [he]
  unfold total
  congr 1
  apply List.map_congr_left
  intro b _
  rw [prescribed_multiplicity hq]
  by_cases h : feasible N entries b <;> simp [onEvent, law, h, factors, edgeProduct, bondFactor]

private theorem prescribed_bound (hq : 0 < q) (t : Odds) (entries : List (V d × Fin q))
    (x : V d) (j : Fin q) :
    mass d q t N (prescribed ((x, j) :: entries)) *
        mass d q t N (pins (entries.map Prod.fst)) ≤
      mass d q t N (prescribed entries) * mass d q t N (pins (x :: entries.map Prod.fst)) := by
  rw [Nat.mul_comm (mass d q t N (prescribed ((x, j) :: entries))),
    pins_mass hq, prescribed_mass hq, prescribed_mass hq, pins_mass hq]
  apply four_functions
  intro a b
  by_cases hb : feasible N ((x, j) :: entries) b
  · have hm : feasible N entries (fun i => a i && b i) := by
      obtain ⟨c, hc, hcb⟩ := hb
      refine ⟨c, fun p hp => hc p (List.mem_cons_of_mem _ hp), ?_⟩
      intro e he h
      exact hcb e he (Bool.and_eq_true_iff.mp h).2
    have hl := law_lattice (q := q) (N := N) hq t
      (qs := x :: entries.map Prod.fst) (fun i hi => List.mem_cons_of_mem x hi) a b
    simpa only [onEvent, ite_eq_left hb, ite_eq_left hm, List.map_cons] using hl
  · simp [onEvent, hb]

private theorem prescribed_pattern (ps : List (V d)) (ξ : V d → Fin q) (f : State d q) :
    prescribed (ps.map fun x => (x, ξ x)) f ↔ pattern ps ξ f := by
  constructor
  · intro h x hx
    exact h _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact h x hx

theorem pattern_bound (hq : 0 < q) (t : Odds) (ps : List (V d)) (ξ : V d → Fin q)
    (x : V d) (j : Fin q) :
    mass d q t N (fun f => pattern ps ξ f ∧ (f x).1 = j) * mass d q t N (pins ps) ≤
    mass d q t N (pattern ps ξ) * mass d q t N (pins (x::ps)) := by
  let entries := ps.map fun y => (y, ξ y)
  have hps : entries.map Prod.fst = ps := by simp [entries, List.map_map, Function.comp_def]
  have hbase : prescribed entries = pattern ps ξ := funext fun f =>
    propext (prescribed_pattern ps ξ f)
  have hext : prescribed ((x, j) :: entries) = (fun f => pattern ps ξ f ∧ (f x).1 = j) := by
    funext f
    apply propext
    have h := prescribed_pattern ps ξ f
    change prescribed entries f ↔ _ at h
    constructor
    · intro hf
      exact ⟨h.mp (fun p hp => hf p (List.mem_cons_of_mem _ hp)), hf (x, j) (by simp)⟩
    · rintro ⟨hf, hj⟩ p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hj
      · exact h.mpr hf p hp
  simpa only [hps, hbase, hext] using prescribed_bound (N := N) hq t entries x j

#print axioms pattern_bound

end Potts.FK
