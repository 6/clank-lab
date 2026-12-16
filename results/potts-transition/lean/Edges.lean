import Reach
import World

namespace Potts

def BondPrice (d q : Nat) (t : Odds) (N : Nat) : Prop :=
  ∀ (es : List (V d × Fin d)) (H : State d q → Prop),
    es.Nodup → (∀ e ∈ es, e.1 ∈ cube d N) →
    (∀ f g, (∀ x, (f x).1 = (g x).1) → H f → H g) →
    (t.u+t.v)^es.length * mass d q t N (fun f => H f ∧ ∀ e ∈ es, (f e.1).2 e.2 = true) ≤
      t.u^es.length * mass d q t N H

private def joins {d : Nat} (e : V d × Fin d) (x y : V d) : Prop :=
  (x = e.1 ∧ y = step e.1 e.2 1) ∨ (y = e.1 ∧ x = step e.1 e.2 1)

private theorem positive_step_coord {d : Nat} {x : V d} {i j : Fin d}
    (h : step x i 1 = step x j 1) : i = j := by
  by_cases hij : i = j
  · exact hij
  · have hi : step x i 1 i = step x j 1 i := congrFun h i
    simp [step, Ne.symm hij] at hi
    omega

private theorem positive_step_no_return {d : Nat} {x y : V d} {i j : Fin d}
    (hxy : y = step x i 1) (hyx : x = step y j 1) : False := by
  have hi : y i = step x i 1 i := congrFun hxy i
  have hj : x i = step y j 1 i := congrFun hyx i
  simp [step] at hi
  by_cases hji : j = i <;> simp [step, hji] at hj <;> omega

private theorem joins_unique {d : Nat} {e e' : V d × Fin d} {x y : V d}
    (he : joins e x y) (he' : joins e' x y) : e = e' := by
  rcases e with ⟨a, i⟩
  rcases e' with ⟨b, j⟩
  rcases he with ⟨hxa, hy⟩ | ⟨hya, hx⟩
  · change x = a at hxa
    subst x
    rcases he' with ⟨hab, hy'⟩ | ⟨hy', hx'⟩
    · change a = b at hab
      subst b
      have hij : i = j := positive_step_coord (hy.symm.trans hy')
      subst j
      rfl
    · change y = b at hy'
      subst b
      exact (positive_step_no_return hy hx').elim
  · change y = a at hya
    subst y
    rcases he' with ⟨hx', hy'⟩ | ⟨hab, hx'⟩
    · change x = b at hx'
      subst b
      exact (positive_step_no_return hx hy').elim
    · change a = b at hab
      subst b
      have hij : i = j := positive_step_coord (hx.symm.trans hx')
      subst j
      rfl

private theorem edge_of_adjOpen {d q : Nat} {f : State d q} {x y : V d}
    (h : AdjOpen f x y) : ∃ e, joins e x y ∧ (f e.1).2 e.2 = true := by
  rcases h with ⟨i, rfl, hi⟩ | ⟨i, rfl, hi⟩
  · exact ⟨(x, i), .inl ⟨rfl, rfl⟩, hi⟩
  · refine ⟨(step x i (-1), i), .inr ⟨rfl, ?_⟩, hi⟩
    funext j
    by_cases hij : i = j <;> simp [step, hij] <;> omega

private theorem walk_start_mem {d q : Nat} {f : State d q} {x y : V d}
    {ws : List (V d)} (h : Walk f x ws y) : x ∈ ws ++ [y] := by
  cases ws with
  | nil =>
    have hxy : x = y := h
    simp [hxy]
  | cons z zs =>
    have hz : z = x := h.1
    simp [hz]

private theorem walk_start_unique {d q : Nat} {f g : State d q} {v w y : V d}
    {ws : List (V d)} (hf : Walk f v ws y) (hg : Walk g w ws y) : v = w := by
  cases ws with
  | nil =>
    have hv : v = y := hf
    have hw : w = y := hg
    exact hv.trans hw.symm
  | cons z zs => exact hf.1.symm.trans hg.1

private theorem walk_bonds {d q : Nat} {f : State d q} {x y : V d}
    {ws : List (V d)} (hw : Walk f x ws y) (hnd : (ws ++ [y]).Nodup) :
    ∃ es : List (V d × Fin d), es.length = ws.length ∧ es.Nodup ∧
      (∀ e ∈ es, e.1 ∈ ws ++ [y] ∧ step e.1 e.2 1 ∈ ws ++ [y]) ∧
      (∀ g : State d q, Walk g x ws y → ∀ e ∈ es, (g e.1).2 e.2 = true) := by
  induction ws generalizing x with
  | nil => exact ⟨[], rfl, by simp, by simp, by simp⟩
  | cons u us ih =>
    obtain ⟨rfl, w, hstep, htail⟩ := hw
    obtain ⟨hx, hndTail⟩ := List.nodup_cons.mp hnd
    obtain ⟨es, hlen, hes, hends, hopen⟩ := ih htail hndTail
    obtain ⟨e, he, _⟩ := edge_of_adjOpen hstep
    have hwmem := walk_start_mem htail
    refine ⟨e :: es, by simp [hlen], List.nodup_cons.mpr ⟨?_, hes⟩, ?_, ?_⟩
    · intro hm
      obtain ⟨ha, hb⟩ := hends e hm
      rcases he with ⟨hxa, _⟩ | ⟨_, hxb⟩
      · exact hx (hxa.symm ▸ ha)
      · exact hx (hxb.symm ▸ hb)
    · intro a ha
      rcases List.mem_cons.mp ha with ha | ha
      · subst a
        change e.1 ∈ u :: (us ++ [y]) ∧ step e.1 e.2 1 ∈ u :: (us ++ [y])
        rcases he with ⟨hua, hwb⟩ | ⟨hwa, hub⟩
        · exact ⟨List.mem_cons.mpr (.inl hua.symm), List.mem_cons_of_mem _ (hwb ▸ hwmem)⟩
        · exact ⟨List.mem_cons_of_mem _ (hwa ▸ hwmem), List.mem_cons.mpr (.inl hub.symm)⟩
      · obtain ⟨ha', hb'⟩ := hends a ha
        exact ⟨List.mem_cons_of_mem _ ha', List.mem_cons_of_mem _ hb'⟩
    · intro g hg a ha
      obtain ⟨_, v, hv, hgtail⟩ := hg
      have hvw := walk_start_unique hgtail htail
      subst v
      rcases List.mem_cons.mp ha with ha | ha
      · subst a
        obtain ⟨b, hb, hbopen⟩ := edge_of_adjOpen hv
        exact joins_unique hb he ▸ hbopen
      · exact hopen g hgtail a ha

theorem openCost_of_bonds {d q r N : Nat} {t : Odds} (hr : r < N) (h : BondPrice d q t N) : OpenCost d q t N r := by
  classical
  intro x ws y hlen hnd hdist
  by_cases hw : ∃ f : State d q, Walk f x ws y
  · obtain ⟨f, hf⟩ := hw
    obtain ⟨es, heslen, hes, hends, hopen⟩ := walk_bonds hf hnd
    have hcube : ∀ e ∈ es, e.1 ∈ cube d N := by
      intro e he
      exact cube_dist (Nat.le_trans (hdist e.1 (hends e he).1) (Nat.le_of_lt hr))
    have hmass : mass d q t N (fun g => Walk g x ws y) ≤
        mass d q t N (fun g => True ∧ ∀ e ∈ es, (g e.1).2 e.2 = true) :=
      eventBound (fun g _ _ hg => ⟨trivial, hopen g hg⟩)
    have hprice := h es (fun _ => True) hes hcube (fun _ _ _ _ => trivial)
    rw [heslen, hlen] at hprice
    exact Nat.le_trans (Nat.mul_le_mul_left _ hmass) hprice
  · have hmass : mass d q t N (fun f => Walk f x ws y) ≤
        mass d q t N (fun _ => False) :=
      eventBound (fun f _ _ hf => hw ⟨f, hf⟩)
    have hzero : mass d q t N (fun _ => False) = 0 := by
      unfold mass
      induction worlds d q N <;> simp_all
    rw [hzero] at hmass
    simp [Nat.eq_zero_of_le_zero hmass]

end Potts
