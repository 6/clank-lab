import Et0l.Geometry.JunctionA.Linked

/-!
# Junctions in Case A: the connecting paths

`e + 2` rays form a chain. The first connecting path joins the first ray to the last one. The next
ones join neighbours in the chain. Each path is chosen far outside the earlier ones.
-/

namespace Et0l.JunctionA

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-- A link uses finitely many points. -/
theorem link_finite {V : Type} {Y : SimpleGraph V} {S : Set V} {a b : V} (h : Link Y S a b) :
    ∃ S' ⊆ S, S'.Finite ∧ b ∈ S' ∧ ∀ x ∈ S', Link Y S' a x := by
  obtain ⟨w, hw⟩ := h
  exact ⟨{x | x ∈ w.support}, hw, w.support.finite_toSet, w.end_mem_support,
    fun x hx => link_of_mem w hx⟩

theorem exists_radius {S : Set G} (hS : S.Finite) : ∃ r, ∀ y ∈ S, dst φ 1 y ≤ r :=
  CaseB.finite_bound hS (fun y r => dst φ 1 y ≤ r) (fun _ _ _ h h' => h'.trans h)
    fun _ _ => ⟨_, le_rfl⟩

/-- Larger than the indices of all points of rays in the ball of radius `r`. -/
def Late {ι : Type} (φ : Fin k → G) (ω : ι → ℕ → G) (r c : ℕ) : Prop :=
  ∀ m i, dst φ 1 (ω m i) ≤ r → i < c

theorem Late.mono {ι : Type} {ω : ι → ℕ → G} {r r' c : ℕ} (h : Late φ ω r' c) (hr : r ≤ r') :
    Late φ ω r c := fun m i hi => h m i (hi.trans hr)

variable {ι : Type} {ω : ι → ℕ → G}

/-- One path of the chain, from the ray `m` to the ray `l`. The part `Z₁` lies in the
neighborhood of the ray `m`, and `Z₂` lies outside it. -/
theorem exists_layer (hφ : IsSymmGen φ) (h : Rays φ ω) {E F D : ℕ} (hEF : E ≤ F) {l m : ι}
    (hlm : l ≠ m) (H : Lk φ ω F (fun j => j ≠ l ∧ j ≠ m) l m) (t : ℕ) :
    ∃ (a b : ℕ) (Z₁ Z₂ : Set G) (t' : ℕ), Late φ ω (t + D) a ∧ Late φ ω (t + D) b ∧
      Z₁ ⊆ Tu φ ω F m ∧ (∀ y ∈ Z₁, Link (cay φ) Z₁ (ω m a) y) ∧ (∀ y ∈ Z₂, y ∉ Tu φ ω F m) ∧
      (∀ y, dst φ (ω l b) y ≤ E → Link (cay φ) (Z₁ ∪ Z₂) (ω m a) y) ∧
      (∀ y ∈ Z₁ ∪ Z₂, t < dst φ 1 y ∧ dst φ 1 y ≤ t' ∧ ∀ j, j ≠ l → j ≠ m → y ∉ Tu φ ω F j) ∧
      ∀ y, dst φ (ω m a) y ≤ E → t < dst φ 1 y ∧ dst φ 1 y ≤ t' := by
  obtain ⟨C, hC⟩ := h.disj hφ F
  obtain ⟨I, hI⟩ := h.index (t + D)
  obtain ⟨b, i', L⟩ := H (t + C + F + I + F + 1)
  set t₂ := t + C + F + I + F + 1
  have far : ∀ y, t + C < dst φ 1 y → ∀ j j', y ∈ Tu φ ω F j → y ∈ Tu φ ω F j' → j = j' :=
    fun y hy j j' a b => by by_contra hn; have := hC j j' hn y a b; omega
  -- points close to a far point
  have near : ∀ x y, t₂ < dst φ 1 x + F → dst φ x y ≤ F → t + C < dst φ 1 y := fun x y hx hy => by
    have h1 := dst_tri hφ 1 y x
    rw [dst_comm hφ y] at h1
    omega
  obtain ⟨x, x', L1, a1, hx', hx2⟩ := split (P := fun y => y ∉ Tu φ ω F m) L
    (fun hy => hlm (far _ (by have := L.left.1; omega) _ _ (mem_Tu F l b) hy))
    (fun hy => hy (mem_Tu F m i'))
  obtain ⟨a, ha⟩ := not_not.1 hx2
  have hfx := hx'.1
  have hfb := L.left.1
  have hfa : t₂ < dst φ 1 (ω m a) + F := by
    have := dst_tri hφ 1 (ω m a) x'
    omega
  obtain ⟨Z₁, h1, h2, h3, h4⟩ := link_finite (link_short hφ ha)
  obtain ⟨W, w1, w2, w3, w4⟩ := link_finite L1.symm
  set Z₂ := W ∪ {y | dst φ (ω l b) y ≤ E}
  have fin2 : Z₂.Finite := w2.union (finite_dst hφ _ _)
  obtain ⟨t', ht'⟩ := exists_radius (φ := φ) ((h2.union fin2).union (finite_dst hφ (ω m a) E))
  have free1 : ∀ y ∈ Z₁, t < dst φ 1 y ∧ ∀ j, j ≠ l → j ≠ m → y ∉ Tu φ ω F j := fun y hy => by
    have h5 := near _ _ (by omega) (h1 hy).1
    exact ⟨by omega, fun j _ hj hyj => hj (far y h5 _ _ hyj ⟨a, (h1 hy).1⟩)⟩
  have freeb : ∀ y, dst φ (ω l b) y ≤ E → t + C < dst φ 1 y ∧ y ∈ Tu φ ω F l := fun y hy =>
    ⟨near _ _ (by omega) (hy.trans hEF), ⟨b, hy.trans hEF⟩⟩
  refine ⟨a, b, Z₁, Z₂, t', fun j i hi => ?_, fun j i hi => ?_, fun y hy => ⟨a, (h1 hy).1⟩, h4, ?_,
    fun y hy => ?_, fun y hy => ⟨?_, ht' y (Or.inl hy), ?_⟩, fun y hy => ⟨?_, ht' y (Or.inr hy)⟩⟩
  · have := hI j i hi
    have := h.norm_le hφ m a
    omega
  · have := hI j i hi
    have := h.norm_le hφ l b
    omega
  · rintro y (hy | hy) hm
    · exact (w1 hy).2 hm
    · have := freeb y hy
      exact hlm (far y this.1 _ _ this.2 hm)
  · refine ((h4 x' h3).mono Set.subset_union_left).trans (Link.cons a1.symm (Or.inl h3) ?_)
    refine ((w4 _ w3).mono fun z hz => Or.inr (Or.inl hz)).trans ?_
    exact (link_ball' hφ hy).mono fun z hz => Or.inr (Or.inr hz)
  · rcases hy with hy | hy | hy
    · exact (free1 y hy).1
    · have := (w1 hy).1.1; omega
    · have := (freeb y hy).1; omega
  · rcases hy with hy | hy | hy
    · exact (free1 y hy).2
    · exact fun j h5 h6 => (w1 hy).1.2 j ⟨h5, h6⟩
    · intro j h5 _ hyj
      have := freeb y hy
      exact h5 (far y this.1 _ _ hyj this.2)
  · have := near _ _ (by omega) (hy.trans hEF)
    omega

/-- The paths of a vertex of degree `e + 1`. Level `p` lies outside the ball of radius `r p` and
well inside the ball of radius `r (p + 1)`. -/
structure Cfg (φ : Fin k → G) {e : ℕ} (ω : Fin (e + 2) → ℕ → G) (E F D : ℕ) where
  r : ℕ → ℕ
  /-- index at which the inner path of a ray ends -/
  a : Fin (e + 2) → ℕ
  /-- index at which the outer path of a ray ends -/
  b : Fin (e + 1) → ℕ
  /-- index on the last ray at which the first path ends -/
  c : ℕ
  /-- the first path -/
  K : Set G
  Z₁ : Fin (e + 1) → Set G
  Z₂ : Fin (e + 1) → Set G
  r_mono : Monotone r
  late_a : ∀ p : Fin (e + 2), Late φ ω (r p + D) (a p)
  late_b : ∀ q : Fin (e + 1), Late φ ω (r (q + 1) + D) (b q)
  late_c : Late φ ω (r 0 + D) c
  c_le : c ≤ a (Fin.last _)
  K_link : ∀ y ∈ K, Link (cay φ) K (ω 0 (a 0)) y
  K_end : ω (Fin.last _) c ∈ K
  K_lvl : ∀ y ∈ K, r 0 < dst φ 1 y ∧ dst φ 1 y + D ≤ r 1
  Z₁_sub : ∀ q, Z₁ q ⊆ Tu φ ω F q.succ
  Z₁_link : ∀ q, ∀ y ∈ Z₁ q, Link (cay φ) (Z₁ q) (ω q.succ (a q.succ)) y
  Z₂_sub : ∀ q, ∀ y ∈ Z₂ q, y ∉ Tu φ ω F q.succ
  Z_link : ∀ q y, dst φ (ω q.castSucc (b q)) y ≤ E →
    Link (cay φ) (Z₁ q ∪ Z₂ q) (ω q.succ (a q.succ)) y
  Z_lvl : ∀ q : Fin (e + 1), ∀ y ∈ Z₁ q ∪ Z₂ q,
    r (q + 1) < dst φ 1 y ∧ dst φ 1 y + D ≤ r (q + 2)
  Z_free : ∀ q, ∀ y ∈ Z₁ q ∪ Z₂ q, ∀ j, j ≠ q.castSucc → j ≠ q.succ → y ∉ Tu φ ω F j
  ball_lvl : ∀ p : Fin (e + 2), ∀ y, dst φ (ω p (a p)) y ≤ E →
    r p < dst φ 1 y ∧ dst φ 1 y + D ≤ r (p + 1)

theorem exists_cfg (hφ : IsSymmGen φ) (h1 : OneEnded φ) {e : ℕ} {ω : Fin (e + 2) → ℕ → G}
    (h : Rays φ ω) {E F : ℕ} (hEF : E ≤ F) (D : ℕ)
    (H : ∀ q : Fin (e + 1), Lk φ ω F (fun m => m ≠ q.castSucc ∧ m ≠ q.succ) q.castSucc q.succ)
    (r₀ : ℕ) : ∃ c : Cfg φ ω E F D, c.r 0 = r₀ := by
  -- the first path
  obtain ⟨I, hI⟩ := h.index (r₀ + D)
  obtain ⟨Δ, hΔ⟩ := h1.2 (r₀ + E + I)
  obtain ⟨a₀, ha₀⟩ := h.exists_far 0 (Δ + r₀ + E + I)
  obtain ⟨c, hc⟩ := h.exists_far (Fin.last (e + 1)) (Δ + r₀ + E + I)
  obtain ⟨K, k1, k2, k3, k4⟩ := link_finite (link_of_joined hφ
    (hΔ (ω 0 a₀) (ω (Fin.last _) c) (by rw [← dst_one]; omega) (by rw [← dst_one]; omega))
    (by omega))
  obtain ⟨r₁, hr₁⟩ := exists_radius (φ := φ) (k2.union (finite_dst hφ (ω 0 a₀) E))
  -- the others
  choose fa fb f₁ f₂ ft p1 p2 p3 p4 p5 p6 p7 p8 using fun (q : Fin (e + 1)) (t : ℕ) =>
    exists_layer hφ h (D := D) hEF (Fin.castSucc_lt_succ (i := q)).ne (H q) t
  let u : ℕ → ℕ := Nat.rec (r₀ + r₁ + D)
    fun n t => if hn : n < e + 1 then t + ft ⟨n, hn⟩ t + D else t
  have hu : ∀ q : Fin (e + 1), u (q + 1) = u q + ft q (u q) + D := fun q => by
    change (if hn : (q : ℕ) < e + 1 then u q + ft ⟨q, hn⟩ (u q) + D else u q) = _
    rw [dite_eq_left q.2]
  have hu1 : ∀ n, u n ≤ u (n + 1) := fun n => by
    change u n ≤ (if hn : n < e + 1 then u n + ft ⟨n, hn⟩ (u n) + D else u n)
    split_ifs <;> omega
  have u0 : u 0 = r₀ + r₁ + D := rfl
  let r : ℕ → ℕ := fun n => Nat.casesOn n r₀ u
  have hr : Monotone r := monotone_nat_of_le_succ fun n => by
    cases n with
    | zero => change r₀ ≤ u 0; omega
    | succ n => exact hu1 n
  refine ⟨{
    r := r
    a := Fin.cons a₀ fun q => fa q (u q)
    b := fun q => fb q (u q)
    c := c
    K := K
    Z₁ := fun q => f₁ q (u q)
    Z₂ := fun q => f₂ q (u q)
    r_mono := hr
    late_a := ?_
    late_b := fun q => p2 q (u q)
    late_c := ?_
    c_le := ?_
    K_link := k4
    K_end := k3
    K_lvl := fun y hy => ⟨?_, ?_⟩
    Z₁_sub := fun q => p3 q (u q)
    Z₁_link := fun q => p4 q (u q)
    Z₂_sub := fun q => p5 q (u q)
    Z_link := fun q => p6 q (u q)
    Z_lvl := fun q y hy => ⟨?_, ?_⟩
    Z_free := fun q y hy => (p7 q (u q) y hy).2.2
    ball_lvl := ?_ }, rfl⟩
  · intro p
    refine Fin.cases ?_ (fun q => ?_) p
    · intro m i hi
      have := hI m i hi
      have := h.norm_le hφ 0 a₀
      change i < a₀
      omega
    · exact p1 q (u q)
  · intro m i hi
    have := hI m i hi
    have := h.norm_le hφ (Fin.last (e + 1)) c
    omega
  · -- the first path is inside the ball of the last one
    have h2 : dst φ 1 (ω (Fin.last (e + 1)) c) ≤ r₁ := hr₁ _ (Or.inl k3)
    have h3 : Late φ ω (u e + D) (fa (Fin.last e) (u e)) := p1 (Fin.last e) (u e)
    have h4 : u 0 ≤ u e := monotone_nat_of_le_succ hu1 (Nat.zero_le e)
    exact (h3 (Fin.last (e + 1)) c (by omega)).le
  · have := k1 hy
    change r₀ < _
    have : r₀ + E + I < dst φ 1 y := this
    omega
  · have := hr₁ y (Or.inl hy)
    change _ ≤ u 0
    omega
  · exact (p7 q (u q) y hy).1
  · have h2 := (p7 q (u q) y hy).2.1
    have h3 := hu q
    change _ ≤ u (q + 1)
    omega
  · intro p
    refine Fin.cases ?_ (fun q => ?_) p
    · intro y hy
      change dst φ (ω 0 a₀) y ≤ E at hy
      have h2 := dst_tri hφ 1 y (ω 0 a₀)
      rw [dst_comm hφ y] at h2
      have h3 := hr₁ y (Or.inr hy)
      change r₀ < _ ∧ _ ≤ u 0
      omega
    · intro y hy
      have h2 := p8 q (u q) y hy
      have h3 := hu q
      change u q < _ ∧ _ ≤ u (q + 1)
      omega

end Et0l.JunctionA
