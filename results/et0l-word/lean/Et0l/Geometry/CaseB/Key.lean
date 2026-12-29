import Et0l.Geometry.CaseB.Tree

/-!
# The key lemma

If all vertex stabilizers of an invariant nested family with bounded boundaries are virtually free,
then the group is virtually free. This replaces the theorem of Karrass, Pietrowski and Solitar on
graphs of groups. The proof checks the condition of `BottleneckInput`.
-/

namespace Et0l.CaseB

open Families Pointwise

variable {H : Type} [Group H] {m : ℕ} {σ : Fin m → H} {E o : Set (Set H)} {D : ℕ}

theorem Coarse.lip (hσ : IsSymmGen σ) {r : H → H} {N L n : ℕ} {τ : Fin n → Stab o}
    {ρ : H → Stab o} (hc : Coarse σ o r N L τ ρ) (u v : Stab o) :
    dd σ (u : H) v ≤ L * dd τ u v := by
  obtain ⟨w, h1, h2⟩ := wlen_spec hc.symm (u⁻¹ * v)
  obtain rfl : u * eval τ w = v := by rw [h2]; group
  rw [show dd τ u (u * eval τ w) = w.length from h1.symm]
  clear h1 h2
  induction w generalizing u with
  | nil => simp [eval, dd_self]
  | cons a w ih =>
    have h1 : dd σ (u : H) (u * τ a : Stab o) ≤ L := by
      have := hc.len a
      unfold dd; simpa using this
    have h2 := ih (u * τ a)
    have h3 := dd_tri hσ (u : H) (u * τ a : Stab o) (u * τ a * eval τ w : Stab o)
    rw [eval_cons, ← mul_assoc, List.length_cons, mul_add]
    omega

/-- A walk that starts in a cut and ends outside passes its boundary, in both directions. -/
theorem cross {g : H} {w : List (Fin m)} {M : Set H} {i t : ℕ} (hit : i ≤ t) (ht : t ≤ w.length)
    (h : ¬ (g * eval σ (w.take i) ∈ M ↔ g * eval σ (w.take t) ∈ M)) :
    ∃ s, i ≤ s ∧ s ≤ t ∧ g * eval σ (w.take s) ∈ bd σ M := by
  by_cases h1 : g * eval σ (w.take i) ∈ M
  · obtain ⟨s, h2, h3, h4, h5⟩ := exists_change (fun s => g * eval σ (w.take s) ∈ M) hit h1
      (by tauto)
    rw [take_succ_eval _ _ (h3.trans_le ht)] at h5
    exact ⟨s, h2, h3.le, _, fun h => h5 (h.1 h4)⟩
  · obtain ⟨s, h2, h3, h4, h5⟩ := exists_change (fun s => g * eval σ (w.take s) ∉ M) hit h1
      (by tauto)
    rw [take_succ_eval _ _ (h3.trans_le ht)] at h5
    exact ⟨s, h2, h3.le, _, fun h => h4 (h.2 (not_not.1 h5))⟩

/-- Between two times, one of which is close to the zone, a walk comes close to the retraction of
the point at the other time. -/
theorem leave (hE : Fam σ E D) {r : H → H} (hr : Retr σ E o D r) (hσ : IsSymmGen σ)
    {g : H} {w : List (Fin m)} {Q : ℕ} {i t : ℕ} (hi : i ≤ w.length) (ht : t ≤ w.length)
    (hQ : dd σ (g * eval σ (w.take t)) (r (g * eval σ (w.take t))) ≤ Q) :
    ∃ s ≤ w.length, (i ≤ s ∧ s ≤ t ∨ t ≤ s ∧ s ≤ i) ∧
      dd σ (g * eval σ (w.take s)) (r (g * eval σ (w.take i))) ≤ Q + D := by
  by_cases h1 : g * eval σ (w.take i) ∈ Zone σ E o
  · exact ⟨i, hi, by omega, by rw [hr.id _ h1, dd_self]; omega⟩
  · obtain ⟨M, hM, -, h2, h3⟩ := hr.top _ h1
    by_cases h4 : g * eval σ (w.take t) ∈ M
    · refine ⟨t, ht, by omega, ?_⟩
      have := dd_tri hσ (g * eval σ (w.take t)) (r (g * eval σ (w.take t)))
        (r (g * eval σ (w.take i)))
      have := h3 _ h4
      omega
    · have h5 : ¬ (g * eval σ (w.take i) ∈ M ↔ g * eval σ (w.take t) ∈ M) := fun h =>
        h4 (h.1 hM.self)
      rcases le_total i t with h | h
      · obtain ⟨s, a, b, c⟩ := cross h ht h5
        exact ⟨s, b.trans ht, Or.inl ⟨a, b⟩, (hE.bdd M hM.mem _ c _ h2).trans (by omega)⟩
      · obtain ⟨s, a, b, c⟩ := cross h hi fun h => h5 h.symm
        exact ⟨s, b.trans hi, Or.inr ⟨a, b⟩, (hE.bdd M hM.mem _ c _ h2).trans (by omega)⟩

/-- The condition for walks that pass one vertex with a virtually free stabilizer. -/
theorem vertex_bound (hB : BottleneckInput) (hσ : IsSymmGen σ) (hE : Fam σ E D) {N : ℕ}
    (hN : ∀ h ∈ Zone σ E o, ∃ j ∈ Stab o, dd σ j h ≤ N) (ho : o ∈ Near σ E)
    (hV : VirtuallyFree (Stab o)) :
    ∃ K, ∀ (g : H) (w w' : List (Fin m)), Geod σ w → eval σ w' = eval σ w →
      (∀ A ∈ E, g ∈ A → g * eval σ w ∈ A → A ∈ o) → ∀ t ≤ w.length,
      dd σ 1 (g * eval σ (w.take t)) ≤ 2 * D →
      ∃ j ≤ w'.length, dd σ (g * eval σ (w.take t)) (g * eval σ (w'.take j)) ≤ K := by
  obtain ⟨r, hr⟩ := exists_retr hσ hE ho.1
  obtain ⟨n, τ, ρ, hc⟩ := exists_coarse hσ hE ho hN hr
  set L := 2 * N + D + 1
  obtain ⟨ε, hε⟩ := (hB (Stab o) n τ hc.symm).1 hV
  let Q := 2 * D + (D + 1) * (2 * D)
  let K1 := 2 * (Q + D) + 2 * N + L * (2 * ε + 1)
  refine ⟨K1 + (Q + D) + 2 * N + 2 * (L * ε) + D, fun g w w' hw hw' hends t ht hz => ?_⟩
  -- the point at time `t` is close to its retraction
  have hQ : dd σ (g * eval σ (w.take t)) (r (g * eval σ (w.take t))) ≤ Q := by
    have h1 := hr.lip hσ hE 1 (g * eval σ (w.take t))
    rw [hr.id 1 ho.2] at h1
    have h2 := dd_tri hσ (g * eval σ (w.take t)) 1 (r (g * eval σ (w.take t)))
    rw [dd_comm hσ _ 1] at h2
    have h3 := Nat.mul_le_mul_left (D + 1) hz
    omega
  obtain ⟨b, hb, hb'⟩ := lift_word hc.step g w
  obtain ⟨b', hy, hy'⟩ := lift_word hc.step g w'
  obtain ⟨c, hc1, hc2⟩ := wlen_spec hc.symm ((ρ g)⁻¹ * ρ (g * eval σ w))
  have hcg : Geod τ c := by unfold Geod; rw [hc2]; exact hc1
  have ebn : eval τ b = eval τ c := by
    have := hb' w.length
    rw [← hb, List.take_length, hb, List.take_length] at this
    rw [hc2]; exact this
  have ebn' : eval τ b' = eval τ c := by
    have := hy' w'.length
    rw [← hy, List.take_length, hy, List.take_length, hw'] at this
    rw [hc2]; exact this
  have H1 := hε c b hcg ebn
  have H2 := hε c b' hcg ebn'
  -- a point of the geodesic of the stabilizer close to both parts of the first walk
  obtain ⟨l, hl, i, hit, i', hti', hi', h1, h2⟩ : ∃ l ≤ c.length, ∃ i ≤ t, ∃ i', t ≤ i' ∧
      i' ≤ w.length ∧ dd τ (eval τ (c.take l)) (eval τ (b.take i)) ≤ ε ∧
      dd τ (eval τ (b.take i)) (eval τ (b.take i')) ≤ 2 * ε + 1 := by
    let P : ℕ → Prop := fun l => ∃ i ≤ t, dd τ (eval τ (c.take l)) (eval τ (b.take i)) ≤ ε
    have P0 : P 0 := ⟨0, Nat.zero_le _, by simp [dd_self]⟩
    by_cases hP : P c.length
    · obtain ⟨i, h1, h2⟩ := hP
      refine ⟨_, le_rfl, i, h1, w.length, ht, le_rfl, h2, ?_⟩
      rw [dd_comm hc.symm]
      rw [List.take_length, ← ebn] at h2
      rw [← hb, List.take_length]; omega
    · obtain ⟨l, -, h1, ⟨i, h2, h3⟩, h4⟩ := exists_change P (Nat.zero_le _) P0 hP
      obtain ⟨i', h5, h6⟩ := H1 (l + 1) h1
      have h7 : t < i' := by
        by_contra h; exact h4 ⟨i', not_lt.1 h, h6⟩
      refine ⟨l, h1.le, i, h2, i', h7.le, hb ▸ h5, h3, ?_⟩
      have h8 := dd_take (σ := τ) 1 c (Nat.le_succ l)
      simp only [dd_mul_left] at h8
      have h9 := dd_tri hc.symm (eval τ (b.take i)) (eval τ (c.take l)) (eval τ (b.take i'))
      have h10 := dd_tri hc.symm (eval τ (c.take l)) (eval τ (c.take (l + 1))) (eval τ (b.take i'))
      rw [dd_comm hc.symm] at h3
      have h11 : dd τ (eval τ (c.take (l + 1))) (eval τ (b.take i')) ≤ ε := h6
      simp only [Nat.succ_eq_add_one] at h8
      omega
  obtain ⟨j, hj, h3⟩ := H2 l hl
  change dd τ (eval τ (c.take l)) (eval τ (b'.take j)) ≤ ε at h3
  -- back to `H`
  have eb : ∀ i, ρ g * eval τ (b.take i) = ρ (g * eval σ (w.take i)) := by
    intro i; rw [hb', mul_inv_cancel_left]
  have ey : ∀ i, ρ g * eval τ (b'.take i) = ρ (g * eval σ (w'.take i)) := by
    intro i; rw [hy', mul_inv_cancel_left]
  rw [← dd_mul_left (ρ g)] at h1 h2 h3
  rw [eb] at h1 h2
  rw [eb] at h2
  rw [ey] at h3
  have g1 := (hc.lip hσ _ _).trans (Nat.mul_le_mul_left L h1)
  have g2 := (hc.lip hσ _ _).trans (Nat.mul_le_mul_left L h2)
  have g3 := (hc.lip hσ _ _).trans (Nat.mul_le_mul_left L h3)
  obtain ⟨s, hs, hs1, hs2⟩ := leave hE hr hσ (hit.trans ht) ht hQ
  obtain ⟨s', hs', hs1', hs2'⟩ := leave hE hr hσ hi' ht hQ
  have a1 : s ≤ t := by omega
  have a2 : t ≤ s' := by omega
  have n1 := hc.near (g * eval σ (w.take i))
  have n2 := hc.near (g * eval σ (w.take i'))
  have n3 := hc.near (g * eval σ (w'.take j))
  -- the two times are close
  have k1 : dd σ (g * eval σ (w.take s)) (g * eval σ (w.take s')) ≤ K1 := by
    have t1 := dd_tri hσ (g * eval σ (w.take s)) (r (g * eval σ (w.take i)))
      (g * eval σ (w.take s'))
    have t2 := dd_tri hσ (r (g * eval σ (w.take i))) (ρ (g * eval σ (w.take i)) : H)
      (g * eval σ (w.take s'))
    have t3 := dd_tri hσ (ρ (g * eval σ (w.take i)) : H) (ρ (g * eval σ (w.take i')))
      (g * eval σ (w.take s'))
    have t4 := dd_tri hσ (ρ (g * eval σ (w.take i')) : H) (r (g * eval σ (w.take i')))
      (g * eval σ (w.take s'))
    rw [dd_comm hσ (r (g * eval σ (w.take i))) (ρ (g * eval σ (w.take i)) : H)] at t2
    rw [dd_comm hσ (r (g * eval σ (w.take i'))) (g * eval σ (w.take s'))] at t4
    omega
  have k2 := (hw.dd_take hσ g (a1.trans a2) hs').trans k1
  have k3 := dd_take (σ := σ) g w a1
  -- the retraction of a point of the second walk is close to this walk
  obtain ⟨j', hj', g4⟩ : ∃ j' ≤ w'.length,
      dd σ (r (g * eval σ (w'.take j))) (g * eval σ (w'.take j')) ≤ D := by
    by_cases hz : g * eval σ (w'.take j) ∈ Zone σ E o
    · exact ⟨j, hy ▸ hj, by rw [hr.id _ hz, dd_self]; omega⟩
    · obtain ⟨M, hM, -, h4, h5⟩ := hr.top _ hz
      have hjl : j ≤ w'.length := hy ▸ hj
      by_cases h6 : g ∈ M
      · have h7 : g * eval σ (w'.take w'.length) ∉ M := by
          rw [List.take_length, hw']; exact fun h => hM.out (hends M hM.mem h6 h)
        obtain ⟨s, -, a, b⟩ := cross (g := g) (σ := σ) hjl le_rfl fun h => h7 (h.1 hM.self)
        exact ⟨s, a, hE.bdd M hM.mem _ h4 _ b⟩
      · obtain ⟨s, -, a, b⟩ := cross (g := g) (σ := σ) (M := M) (Nat.zero_le j) hjl
          fun h => h6 (by simpa [eval] using h.2 hM.self)
        exact ⟨s, a.trans hjl, hE.bdd M hM.mem _ h4 _ b⟩
  refine ⟨j', hj', ?_⟩
  have t1 := dd_tri hσ (g * eval σ (w.take t)) (g * eval σ (w.take s)) (g * eval σ (w'.take j'))
  have t2 := dd_tri hσ (g * eval σ (w.take s)) (r (g * eval σ (w.take i)))
    (g * eval σ (w'.take j'))
  have t3 := dd_tri hσ (r (g * eval σ (w.take i))) (ρ (g * eval σ (w.take i)) : H)
    (g * eval σ (w'.take j'))
  have t4 := dd_tri hσ (ρ (g * eval σ (w.take i)) : H) (ρ g * eval τ (c.take l) : Stab o)
    (g * eval σ (w'.take j'))
  have t5 := dd_tri hσ (ρ g * eval τ (c.take l) : Stab o) (ρ (g * eval σ (w'.take j)) : H)
    (g * eval σ (w'.take j'))
  have t6 := dd_tri hσ (ρ (g * eval σ (w'.take j)) : H) (r (g * eval σ (w'.take j)))
    (g * eval σ (w'.take j'))
  rw [dd_comm hσ (g * eval σ (w.take t)) (g * eval σ (w.take s))] at t1
  rw [dd_comm hσ (r (g * eval σ (w.take i))) (ρ (g * eval σ (w.take i)) : H)] at t3
  rw [dd_comm hσ (ρ (g * eval σ (w.take i)) : H) (ρ g * eval τ (c.take l) : Stab o)] at t4
  omega

/-- The median of three elements is a vertex. -/
def med (E : Set (Set H)) (x y z : H) : Set (Set H) :=
  {A ∈ E | x ∈ A ∧ y ∈ A ∨ y ∈ A ∧ z ∈ A ∨ x ∈ A ∧ z ∈ A}

theorem ori_med (hσ : IsSymmGen σ) (hE : Fam σ E D) (x y z : H) : Ori E (med E x y z) where
  sub := fun _ h => h.1
  xor := by
    intro A hA
    simp only [med, Set.mem_setOf_eq, hE.compl A hA, hA, true_and, Set.mem_compl_iff]
    tauto
  meet := by
    rintro A ⟨-, hA⟩ B ⟨-, hB⟩
    by_cases h1 : x ∈ A ∩ B
    · exact ⟨x, h1⟩
    by_cases h2 : y ∈ A ∩ B
    · exact ⟨y, h2⟩
    refine ⟨z, ?_⟩
    simp only [Set.mem_inter_iff] at *
    tauto
  fin := by
    intro h
    refine ((sep_finite hσ hE h x).union (sep_finite hσ hE h z)).subset ?_
    rintro A ⟨h1, h2, h3⟩
    by_cases hx : x ∈ A
    · refine Or.inr ⟨h1, h2, fun hz => h3 ⟨h1, Or.inr (Or.inr ⟨hx, hz⟩)⟩⟩
    · exact Or.inl ⟨h1, h2, hx⟩

/-- **Key lemma.** If the stabilizers of all vertices near `1` are virtually free, then so is the
group. -/
theorem virtuallyFree_of_stab (hB : BottleneckInput) (hσ : IsSymmGen σ) (hE : Fam σ E D)
    (hV : ∀ o ∈ Near σ E, VirtuallyFree (Stab o)) : VirtuallyFree H := by
  obtain ⟨N, hN⟩ := exists_proj hσ hE
  obtain ⟨K, hK⟩ := finite_bound (near_finite hE) _ (fun o n n' h1 h2 g w w' a b c t d e => by
      obtain ⟨j, h3, h4⟩ := h2 g w w' a b c t d e
      exact ⟨j, h3, h4.trans h1⟩) fun o ho => vertex_bound hB hσ hE (hN o ho) ho (hV o ho)
  refine (hB H m σ hσ).2 ⟨K, fun w w' hw hw' t ht => ?_⟩
  let p := eval σ (w.take t)
  let o := med E 1 p (eval σ w)
  have ho : Ori E o := ori_med hσ hE _ _ _
  obtain ⟨z, hz, hzp⟩ : ∃ z ∈ Zone σ E o, dd σ z p ≤ 2 * D := by
    by_cases hp : p ∈ Zone σ E o
    · exact ⟨p, hp, by rw [dd_self]; omega⟩
    · obtain ⟨M, hM, -⟩ := exists_top_of_notMem hE ho hp
      have h1 : (1 : H) ∉ M := fun h => hM.out ⟨hM.mem, Or.inl ⟨h, hM.self⟩⟩
      have h2 : eval σ w ∉ M := fun h => hM.out ⟨hM.mem, Or.inr (Or.inl ⟨hM.self, h⟩)⟩
      have hp1 : 1 * eval σ (w.take t) ∈ M := by rw [one_mul]; exact hM.self
      obtain ⟨s, -, a1, a2⟩ := cross (g := 1) (σ := σ) (M := M) (Nat.zero_le t) ht
        fun h => h1 (by simpa [eval] using h.2 hp1)
      obtain ⟨s', b1, b2, b3⟩ := cross (g := 1) (σ := σ) (M := M) ht le_rfl
        fun h => h2 (by simpa using h.1 hp1)
      refine ⟨_, hM.bd_sub hE ho a2, ?_⟩
      have h3 := (hw.dd_take hσ 1 (a1.trans b1) b2).trans (hE.bdd M hM.mem _ a2 _ b3)
      have h4 := dd_take (σ := σ) 1 w a1
      rw [one_mul (eval σ (w.take t))] at h4
      exact h4.trans (by omega)
  have hn : z⁻¹ • o ∈ Near σ E := by
    refine ⟨ho.smul hE _, ?_⟩
    simpa using (zone_smul (σ := σ) (o := o) hE (g := z⁻¹) (h := z)).2 hz
  obtain ⟨j, h1, h2⟩ := hK _ hn z⁻¹ w w' hw hw' (by
    intro A hA h1 h2
    rw [mem_smul_ori, inv_inv]
    refine ⟨hE.smul _ _ hA, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
    · rw [mem_smul_cut]; simpa using h1
    · rw [mem_smul_cut]; exact h2) t ht (by
    rw [← dd_mul_left z]; simpa using hzp)
  rw [dd_mul_left] at h2
  exact ⟨j, h1, h2⟩

end Et0l.CaseB
