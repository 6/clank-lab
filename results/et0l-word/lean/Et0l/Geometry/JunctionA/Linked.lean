import Et0l.Geometry.JunctionA.Rays
import Et0l.Geometry.CaseB.Tree

/-!
# Junctions in Case A: linked rays

In a one-ended group, two of finitely many rays are linked if they are joined far out by a walk that
avoids the neighborhoods of the others. Among five rays there are four that form a chain.
-/

namespace Et0l.JunctionA

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G} {ι : Type} {ω : ι → ℕ → G}

/-- The neighborhood of a ray. -/
def Tu (φ : Fin k → G) (ω : ι → ℕ → G) (F : ℕ) (m : ι) : Set G := {y | ∃ i, dst φ (ω m i) y ≤ F}

theorem dst_one (g : G) : dst φ 1 g = wlen φ g := by simp [dst]

theorem mem_Tu (F : ℕ) (m : ι) (i : ℕ) : ω m i ∈ Tu φ ω F m := ⟨i, by simp [dst_self]⟩

/-- Far out the neighborhoods of different rays are disjoint. -/
theorem Rays.disj (hφ : IsSymmGen φ) (h : Rays φ ω) (F : ℕ) :
    ∃ C, ∀ m m', m ≠ m' → ∀ y ∈ Tu φ ω F m, y ∈ Tu φ ω F m' → dst φ 1 y ≤ C := by
  obtain ⟨C, hC⟩ := h.sep (2 * F)
  refine ⟨C + F, fun m m' hm y ⟨i, hi⟩ ⟨i', hi'⟩ => ?_⟩
  have h1 := dst_tri hφ (ω m i) y (ω m' i')
  rw [dst_comm hφ y] at h1
  have h2 := hC m m' hm i i' (by omega)
  have h3 := dst_tri hφ 1 (ω m i) y
  have h4 := h.norm_le hφ m i
  omega

theorem Rays.exists_far (h : Rays φ ω) (j : ι) (r : ℕ) : ∃ i, r < dst φ 1 (ω j i) := by
  obtain ⟨C, hC⟩ := h.index r
  refine ⟨C + 1, ?_⟩
  by_contra hc
  have := hC j (C + 1) (not_lt.1 hc)
  omega

/-- A part of a ray. -/
theorem Rays.link (hφ : IsSymmGen φ) (h : Rays φ ω) (j : ι) (i l : ℕ) :
    Link (cay φ) {y | ∃ s, i ≤ s ∧ s ≤ i + l ∧ y = ω j s} (ω j i) (ω j (i + l)) := by
  induction l with
  | zero => exact Link.refl ⟨i, le_rfl, le_rfl, rfl⟩
  | succ l ih =>
    have h1 : Link (cay φ) {y | ∃ s, i ≤ s ∧ s ≤ i + (l + 1) ∧ y = ω j s} (ω j i) (ω j (i + l)) := by
      refine ih.mono ?_
      rintro y ⟨s, a, b, c⟩
      exact ⟨s, a, by omega, c⟩
    by_cases he : ω j (i + l) = ω j (i + (l + 1))
    · rw [← he]; exact h1
    · exact h1.trans (Link.cons ((cay_adj hφ).2 ⟨he, h.step j (i + l)⟩)
        ⟨i + l, by omega, by omega, rfl⟩ (Link.refl ⟨i + (l + 1), by omega, le_rfl, rfl⟩))

/-- Outside the ball of radius `t` and away from the rays in `A`. -/
def Free (φ : Fin k → G) (ω : ι → ℕ → G) (F : ℕ) (A : ι → Prop) (t : ℕ) : Set G :=
  {y | t < dst φ 1 y ∧ ∀ m, A m → y ∉ Tu φ ω F m}

/-- The rays `j`, `l` are joined arbitrarily far out, away from the rays in `A`. -/
def Lk (φ : Fin k → G) (ω : ι → ℕ → G) (F : ℕ) (A : ι → Prop) (j l : ι) : Prop :=
  ∀ t, ∃ i i', Link (cay φ) (Free φ ω F A t) (ω j i) (ω l i')

theorem Lk.symm {F : ℕ} {A : ι → Prop} {j l : ι} (h : Lk φ ω F A j l) : Lk φ ω F A l j :=
  fun t => by obtain ⟨i, i', h1⟩ := h t; exact ⟨i', i, h1.symm⟩

theorem Lk.mono {F : ℕ} {A B : ι → Prop} (hAB : ∀ m, B m → A m) {j l : ι}
    (h : Lk φ ω F A j l) : Lk φ ω F B j l := fun t => by
  obtain ⟨i, i', h1⟩ := h t
  exact ⟨i, i', h1.mono fun y hy => ⟨hy.1, fun m hm => hy.2 m (hAB m hm)⟩⟩

/-- Two links can be joined along a ray. -/
theorem Lk.trans (hφ : IsSymmGen φ) (h : Rays φ ω) {F : ℕ} {A : ι → Prop} {j c l : ι}
    (hc : ¬ A c) (h1 : Lk φ ω F A j c) (h2 : Lk φ ω F A c l) : Lk φ ω F A j l := by
  intro t
  obtain ⟨C, hC⟩ := h.index t
  obtain ⟨C', hC'⟩ := h.sep F
  obtain ⟨i, i₁, h3⟩ := h1 (t + C + C')
  obtain ⟨i₂, i', h4⟩ := h2 (t + C + C')
  have sub : Free φ ω F A (t + C + C') ⊆ Free φ ω F A t := fun y hy =>
    ⟨by have := hy.1; omega, hy.2⟩
  have h5 := h3.right.1.trans_le (h.norm_le hφ c i₁)
  have h6 := h4.left.1.trans_le (h.norm_le hφ c i₂)
  have mid : ∀ s, t + C + C' < s → ω c s ∈ Free φ ω F A t := fun s hs => by
    refine ⟨by by_contra hn; have := hC c s (not_lt.1 hn); omega, ?_⟩
    rintro m hm ⟨i, hi⟩
    rw [dst_comm hφ] at hi
    have := hC' c m (by rintro rfl; exact hc hm) s i hi
    omega
  refine ⟨i, i', (h3.mono sub).trans (Link.trans ?_ (h4.mono sub))⟩
  rcases le_total i₁ i₂ with hi | hi
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    refine (h.link hφ c i₁ d).mono ?_
    rintro _ ⟨s, a, -, rfl⟩; exact mid s (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    refine (h.link hφ c i₂ d).symm.mono ?_
    rintro _ ⟨s, a, -, rfl⟩; exact mid s (by omega)

/-- For each partition of the rays there is a link between the parts, far out. -/
theorem cross_at (hφ : IsSymmGen φ) (h1 : OneEnded φ) (h : Rays φ ω) (F : ℕ) {A : Set ι}
    (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) (t : ℕ) : ∃ j ∈ A, ∃ l ∉ A, ∃ i i',
      Link (cay φ) (Free φ ω F (fun m => m ≠ j ∧ m ≠ l) t) (ω j i) (ω l i') := by
  obtain ⟨C, hC⟩ := h.disj hφ F
  obtain ⟨Δ, hΔ⟩ := h1.2 (t + C + F)
  obtain ⟨j₀, hj₀⟩ := hA
  obtain ⟨l₀, hl₀⟩ := hA'
  obtain ⟨i₀, hi₀⟩ := h.exists_far j₀ (Δ + t + C + F)
  obtain ⟨i₁, hi₁⟩ := h.exists_far l₀ (Δ + t + C + F)
  have L := link_of_joined hφ (hΔ (ω j₀ i₀) (ω l₀ i₁) (by rw [← dst_one]; omega)
    (by rw [← dst_one]; omega)) (by omega)
  set S := {y | t + C + F < dst φ 1 y}
  have far : ∀ y ∈ S, ∀ m m', y ∈ Tu φ ω F m → y ∈ Tu φ ω F m' → m = m' := fun y hy m m' a b => by
    by_contra hn; have := hC m m' hn y a b; have : t + C + F < _ := hy; omega
  -- the first point near a ray outside `A`
  obtain ⟨x, x', L1, a1, hx', hx2⟩ := split (P := fun y => ∀ l ∉ A, y ∉ Tu φ ω F l) L
    (fun l hl hy => hl (far _ L.left _ _ (mem_Tu F j₀ i₀) hy ▸ hj₀))
    (fun hy => hy l₀ hl₀ (mem_Tu F l₀ i₁))
  push Not at hx2
  obtain ⟨l, hl, hx'l⟩ := hx2
  -- the last point before it near a ray in `A`
  obtain ⟨j, hj, v, hvS, hvj, L2⟩ : ∃ j ∈ A, ∃ v ∈ S, v ∈ Tu φ ω F j ∧
      Link (cay φ) {y | y ∈ S ∧ ∀ m, m ≠ j → m ≠ l → y ∉ Tu φ ω F m} v x' := by
    have hx'' : ∀ j, x' ∈ {y | y ∈ S ∧ ∀ m, m ≠ j → m ≠ l → y ∉ Tu φ ω F m} := fun j =>
      ⟨hx', fun m _ hm hy => hm (far x' hx' _ _ hy hx'l)⟩
    by_cases hP : ∀ j ∈ A, x ∉ Tu φ ω F j
    · obtain ⟨u, v, L3, a2, hv, hv2⟩ := split (P := fun y => ∀ j ∈ A, y ∉ Tu φ ω F j) L1.symm hP
        (fun hy => hy j₀ hj₀ (mem_Tu F j₀ i₀))
      push Not at hv2
      obtain ⟨j, hj, hvj⟩ := hv2
      refine ⟨j, hj, v, hv.1, hvj, Link.cons a2.symm
        ⟨hv.1, fun m hm _ hy => hm (far v hv.1 _ _ hy hvj)⟩ (Link.trans (b := x) ?_ ?_)⟩
      · refine L3.symm.mono fun y hy => ⟨hy.1.1, fun m _ _ => ?_⟩
        by_cases hm : m ∈ A
        · exact hy.2 m hm
        · exact hy.1.2 m hm
      · refine Link.cons a1 ⟨L1.right.1, fun m _ _ => ?_⟩ (Link.refl (hx'' j))
        by_cases hm : m ∈ A
        · exact hP m hm
        · exact L1.right.2 m hm
    · push Not at hP
      obtain ⟨j, hj, hxj⟩ := hP
      exact ⟨j, hj, x, L1.right.1, hxj, Link.cons a1
        ⟨L1.right.1, fun m hm _ hy => hm (far x L1.right.1 _ _ hy hxj)⟩ (Link.refl (hx'' j))⟩
  -- short walks to the two rays
  have short : ∀ m, ∀ v ∈ S, v ∈ Tu φ ω F m → (m = j ∨ m = l) → ∃ i,
      Link (cay φ) (Free φ ω F (fun m => m ≠ j ∧ m ≠ l) t) (ω m i) v := by
    rintro m v hv ⟨i, hi⟩ hm
    refine ⟨i, (link_short hφ hi).mono fun y hy => ?_⟩
    have h2 := dst_tri hφ 1 y v
    rw [dst_comm hφ y] at h2
    have h3 : t + C + F < dst φ 1 v := hv
    have h4 := hy.2
    refine ⟨by omega, fun m' hm' hy' => ?_⟩
    have h5 := hC m' m (by rintro rfl; rcases hm with rfl | rfl; exacts [hm'.1 rfl, hm'.2 rfl]) y hy'
      ⟨i, hy.1⟩
    omega
  obtain ⟨i, h2⟩ := short j v hvS hvj (Or.inl rfl)
  obtain ⟨i', h3⟩ := short l x' hx' hx'l (Or.inr rfl)
  refine ⟨j, hj, l, hl, i, i', h2.trans (Link.trans (L2.mono fun y hy => ⟨?_, fun m hm =>
    hy.2 m hm.1 hm.2⟩) h3.symm)⟩
  have : t + C + F < _ := hy.1
  omega

theorem cross_linked [Finite ι] (hφ : IsSymmGen φ) (h1 : OneEnded φ) (h : Rays φ ω) (F : ℕ)
    {A : Set ι} (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) :
    ∃ j ∈ A, ∃ l ∉ A, Lk φ ω F (fun m => m ≠ j ∧ m ≠ l) j l := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := CaseB.finite_bound (Set.toFinite {p : ι × ι | p.1 ∈ A ∧ p.2 ∉ A})
    (fun p t => ¬ ∃ i i', Link (cay φ) (Free φ ω F (fun m => m ≠ p.1 ∧ m ≠ p.2) t)
      (ω p.1 i) (ω p.2 i'))
    (fun p n n' hn h2 ⟨i, i', h3⟩ => h2 ⟨i, i', h3.mono fun y hy => ⟨hn.trans_lt hy.1, hy.2⟩⟩)
    fun p hp => by
      have := hcon p.1 hp.1 p.2 hp.2
      unfold Lk at this
      push Not at this
      obtain ⟨t, ht⟩ := this
      exact ⟨t, fun ⟨i, i', h2⟩ => ht i i' h2⟩
  obtain ⟨j, hj, l, hl, i, i', h2⟩ := cross_at hφ h1 h F hA hA' t
  exact ht (j, l) ⟨hj, hl⟩ ⟨i, i', h2⟩

/-! ## Four rays in a chain -/

/-- A connected graph with five vertices contains a path with four vertices or a vertex with four
neighbours. -/
theorem path_or_star (L : Fin 5 → Fin 5 → Prop) (hs : ∀ a b, L a b → L b a)
    (hc : ∀ A : Set (Fin 5), A.Nonempty → Aᶜ.Nonempty → ∃ j ∈ A, ∃ l ∉ A, L j l) :
    ∃ v : Fin 4 → Fin 5, Function.Injective v ∧
      ((L (v 0) (v 1) ∧ L (v 1) (v 2) ∧ L (v 2) (v 3)) ∨
        ∃ c, (∀ i, v i ≠ c) ∧ ∀ i, L c (v i)) := by
  have more : ∀ a b c d : Fin 5, ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by decide
  have inj : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      Function.Injective ![a, b, c, d] := by
    intro a b c d h1 h2 h3 h4 h5 h6 i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have path : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      L a b → L b c → L c d → ∃ v : Fin 4 → Fin 5, Function.Injective v ∧
      ((L (v 0) (v 1) ∧ L (v 1) (v 2) ∧ L (v 2) (v 3)) ∨
        ∃ c, (∀ i, v i ≠ c) ∧ ∀ i, L c (v i)) := fun a b c d h1 h2 h3 h4 h5 h6 l1 l2 l3 =>
    ⟨_, inj a b c d h1 h2 h3 h4 h5 h6, Or.inl ⟨l1, l2, l3⟩⟩
  -- a vertex with two neighbours
  have two : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → L a b → L a c → ∃ v : Fin 4 → Fin 5,
      Function.Injective v ∧ ((L (v 0) (v 1) ∧ L (v 1) (v 2) ∧ L (v 2) (v 3)) ∨
        ∃ c, (∀ i, v i ≠ c) ∧ ∀ i, L c (v i)) := by
    intro a b c hab hac hbc l1 l2
    obtain ⟨j, hj, d, hd, l3⟩ := hc {a, b, c} ⟨a, by simp⟩ (by
      obtain ⟨x, h1, h2, h3, -⟩ := more a b c c
      exact ⟨x, by simp [h1, h2, h3]⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj hd
    obtain ⟨da, db, dc⟩ := hd
    rcases hj with rfl | rfl | rfl
    · obtain ⟨j', hj, e, he, l4⟩ := hc {j, b, c, d} ⟨j, by simp⟩ (by
        obtain ⟨x, h1, h2, h3, h4⟩ := more j b c d
        exact ⟨x, by simp [h1, h2, h3, h4]⟩)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj he
      obtain ⟨ea, eb, ec, ed⟩ := he
      rcases hj with rfl | rfl | rfl | rfl
      · refine ⟨_, inj b c d e hbc (Ne.symm db) (Ne.symm eb) (Ne.symm dc) (Ne.symm ec)
          (Ne.symm ed), Or.inr ⟨j', fun i => ?_, fun i => ?_⟩⟩
        · fin_cases i
          exacts [Ne.symm hab, Ne.symm hac, da, ea]
        · fin_cases i
          exacts [l1, l2, l3, l4]
      · exact path e j' j c eb ea ec (Ne.symm hab) hbc hac (hs _ _ l4) (hs _ _ l1) l2
      · exact path e j' j b ec ea eb (Ne.symm hac) (Ne.symm hbc) hab (hs _ _ l4) (hs _ _ l2) l1
      · exact path e j' j b ed ea eb da db hab (hs _ _ l4) (hs _ _ l3) l1
    · exact path d j a c db da dc (Ne.symm hab) hbc hac (hs _ _ l3) (hs _ _ l1) l2
    · exact path d j a b dc da db (Ne.symm hac) (Ne.symm hbc) hab (hs _ _ l3) (hs _ _ l2) l1
  obtain ⟨a, ha, b, hb, l1⟩ := hc {0} ⟨0, rfl⟩ ⟨1, by simp⟩
  have hab : a ≠ b := by rintro rfl; exact hb ha
  obtain ⟨j, hj, c, hc', l2⟩ := hc {a, b} ⟨a, by simp⟩ (by
    obtain ⟨x, h1, h2, -⟩ := more a b b b
    exact ⟨x, by simp [h1, h2]⟩)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj hc'
  rcases hj with rfl | rfl
  · exact two j b c hab (Ne.symm hc'.1) (Ne.symm hc'.2) l1 l2
  · exact two j a c (Ne.symm hab) (Ne.symm hc'.2) (Ne.symm hc'.1) (hs _ _ l1) l2

/-- Among five rays there are four such that each two neighbours are linked away from the other
two. -/
theorem exists_chain {ω : Fin 5 → ℕ → G} (hφ : IsSymmGen φ) (h1 : OneEnded φ) (h : Rays φ ω)
    (F : ℕ) : ∃ v : Fin 4 → Fin 5, Function.Injective v ∧ ∀ j : Fin 3,
      Lk φ (fun m => ω (v m)) F (fun m => m ≠ j.castSucc ∧ m ≠ j.succ) j.castSucc j.succ := by
  obtain ⟨v, hv, hL⟩ := path_or_star (fun j l => Lk φ ω F (fun m => m ≠ j ∧ m ≠ l) j l)
    (fun a b h2 => h2.symm.mono fun m hm => hm.symm) fun A hA hA' => cross_linked hφ h1 h F hA hA'
  -- links between chosen rays
  have pull : ∀ (B : Fin 4 → Prop) (j l : Fin 4), Lk φ ω F (fun m => ∃ m', B m' ∧ v m' = m) (v j) (v l) →
      Lk φ (fun m => ω (v m)) F B j l := fun B j l h2 t => by
    obtain ⟨i, i', h3⟩ := h2 t
    exact ⟨i, i', h3.mono fun y hy => ⟨hy.1, fun m hm => hy.2 (v m) ⟨m, hm, rfl⟩⟩⟩
  refine ⟨v, hv, fun j => pull _ _ _ ?_⟩
  rcases hL with ⟨l1, l2, l3⟩ | ⟨c, hc, hL⟩
  · have : Lk φ ω F (fun m => m ≠ v j.castSucc ∧ m ≠ v j.succ) (v j.castSucc) (v j.succ) := by
      fin_cases j
      exacts [l1, l2, l3]
    refine this.mono ?_
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨hv.ne hm.1, hv.ne hm.2⟩
  · have h2 : ∀ l, (∀ m, m ≠ j.castSucc ∧ m ≠ j.succ → m ≠ l) →
        Lk φ ω F (fun m => ∃ m', (m' ≠ j.castSucc ∧ m' ≠ j.succ) ∧ v m' = m) c (v l) := by
      intro l hl
      refine (hL l).mono ?_
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨hc m, hv.ne (hl m hm)⟩
    exact Lk.trans hφ h (by rintro ⟨m, -, hm⟩; exact hc m hm) (h2 _ fun m hm => hm.1).symm
      (h2 _ fun m hm => hm.2)

end Et0l.JunctionA
