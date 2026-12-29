import Et0l.Geometry.Assembly.Ports
import Et0l.Geometry.Junction
import Et0l.Geometry.Edge.Config

/-!
# One vertex and one edge in the coordinates of the tour

`Joint` is the conclusion for a vertex, for the ports of the tree and without the choice of an
origin. `Trk` is the conclusion for an edge, with the two ends in the order lower and upper vertex
instead of the order of their ranks.
-/

namespace Et0l.Assembly

open Et0l.Families Et0l.Edge Et0l.Junction

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G} {P : ℕ}

/-! ## Vertices -/

theorem rot_eq {d : ℕ} (i : Fin d) (e : Fin d → Bool) (e' : ℕ → Bool) (he : ∀ i : Fin d, e' i = e i)
    (τ : Bool) : ∃ q : Fin d, (q : ℕ) = pc d e' i τ ∧
      ((q = i ∧ τ = e q) ∨ (finRotate d q = i ∧ τ = !e (finRotate d q))) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by have := i.2; omega⟩
  unfold pc
  rw [he]
  split_ifs with h
  · exact ⟨i, rfl, Or.inl ⟨rfl, h⟩⟩
  · refine ⟨⟨(i + (m + 1 - 1)) % (m + 1), Nat.mod_lt _ (by omega)⟩, rfl, Or.inr ?_⟩
    have h1 : finRotate (m + 1) ⟨(i + (m + 1 - 1)) % (m + 1), Nat.mod_lt _ (by omega)⟩ = i := by
      rw [finRotate_apply]
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod,
        show (i : ℕ) + (m + 1 - 1) + 1 = i + (m + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.2]
    rw [h1]
    refine ⟨rfl, ?_⟩
    revert h
    cases τ <;> cases e i <;> simp

/-- What `Supplies` gives for the ports of a vertex, at the scales in `N`. -/
def JOK (φ : Fin k → G) (d T Q : ℕ) (N : Set ℕ) (R : Fin d → ℕ) (D : Fin d → Bool → Set G)
    (a : Fin d → G) (f : Fin d → Fam G P) : Prop :=
  ∀ t, ∃ t' n₀, ∀ n ∈ N, n₀ ≤ n → ∀ (x : Fin d → Fin (n ^ P)) (σ : Fin d → Bool)
    (S : Fin d → Bool → Set G) (e : Fin d → Bool → G),
    Arrive φ d n t' T R D a (fun p => (f p).U n (x p)) σ S e → ∃ ε S' Ψ, Connect φ d t T Q S e ε S' Ψ

theorem JOK.mono {d T Q : ℕ} {N N' : Set ℕ} {R : Fin d → ℕ} {D : Fin d → Bool → Set G}
    {a : Fin d → G} {f : Fin d → Fam G P} (hN : N' ⊆ N) (h : JOK φ d T Q N R D a f) :
    JOK φ d T Q N' R D a f := fun t => by
  obtain ⟨t', n₀, h1⟩ := h t
  exact ⟨t', n₀, fun n hn => h1 n (hN hn)⟩

/-- The tracks `S₀` that arrive at the vertex `v` with the origin `X`. The track with the sign `τ` of
the port `p` ends in the point `b₀ p τ`, far from the vertex. -/
structure Come (φ : Fin k → G) (H n t' T : ℕ) (v : Vtx) (X : G) (R : Port → ℕ)
    (D : Port → Bool → Set G) (a : Port → G) (u : Port → ℕ → G) (σ : Port → Bool)
    (S₀ : Port → Bool → Set G) (b₀ : Port → Bool → G) : Prop where
  finite : ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∀ τ, (S₀ p τ).Finite
  link : ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∀ τ, ∃ α ∈ D p (xor (σ p) τ), dst φ 1 α ≤ R p ∧
    Link (cay φ) (S₀ p τ) (X * a p * α) (b₀ p τ)
  far : ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∀ τ, t' < dst φ X (b₀ p τ)
  tube : ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∀ τ, ∀ g ∈ S₀ p τ, dst φ X g ≤ t' →
    ∃ i ≤ n, dst φ (X * a p * u p i) g ≤ R p
  apart : ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∀ g ∈ S₀ p false, ∀ h ∈ S₀ p true,
    dst φ X g ≤ t' → 1000 * T < dst φ g h
  apart_term : ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∀ τ, ∀ g ∈ S₀ p τ, dst φ X g ≤ t' →
    ∀ α ∈ D p (xor (σ p) !τ), 1000 * T < dst φ g (X * a p * α)

/-- The connections `Ψ` at `v`, the shortened tracks `S₁` and their ends `A` at `v`. -/
structure Joint (φ : Fin k → G) (H t T Q : ℕ) (v : Vtx) (X : G) (S₀ : Port → Bool → Set G)
    (b₀ : Port → Bool → G) (e : ℕ → Bool) (Ψ : ℕ → Set G) (S₁ : Port → Bool → Set G)
    (A : Port → Bool → G) : Prop where
  sub : ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∀ τ, S₁ p τ ⊆ S₀ p τ
  mem : ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∀ τ, A p τ ∈ Ψ (pc (deg H v) e (pos p) τ)
  link : ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∀ τ, Link (cay φ) (S₁ p τ) (A p τ) (b₀ p τ)
  ball : ∀ q, ∀ g ∈ Ψ q, dst φ X g ≤ Q
  conn : ∀ q, ∀ g ∈ Ψ q, ∀ h ∈ Ψ q, Link (cay φ) (Ψ q) g h
  apart : ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∀ p' : Port, IsEdge H p'.1 → p'.vtx = v → ∀ τ τ',
    pc (deg H v) e (pos p) τ ≠ pc (deg H v) e (pos p') τ' →
    ∀ g ∈ Ψ (pc (deg H v) e (pos p) τ) ∪ S₁ p τ, ∀ h ∈ Ψ (pc (deg H v) e (pos p') τ') ∪ S₁ p' τ',
      dst φ X g ≤ t → dst φ X h ≤ t → T < dst φ g h

theorem dst_inv (X g h : G) : dst φ g (X⁻¹ * h) = dst φ (X * g) h := by
  rw [← dst_mul X, mul_inv_cancel_left]

/-- `JOK` in the coordinates of the tour. -/
theorem JOK.joint {H T Q : ℕ} (hH : 1 ≤ H) {v : Vtx} (hv : v.length ≤ H) {N : Set ℕ} {R : Port → ℕ}
    {D : Port → Bool → Set G} {a : Port → G} {f : Port → Fam G P}
    (hJ : JOK φ (deg H v) T Q N (fun i => R (prt v i)) (fun i => D (prt v i)) (fun i => a (prt v i))
      (fun i => f (prt v i))) (t : ℕ) :
    ∃ t' n₀, ∀ n ∈ N, n₀ ≤ n → ∀ (x : Port → Fin (n ^ P)) (X : G) σ S₀ b₀,
      Come φ H n t' T v X R D a (fun p => (f p).U n (x p)) σ S₀ b₀ →
      ∃ e Ψ S₁ A, Joint φ H t T Q v X S₀ b₀ e Ψ S₁ A := by
  obtain ⟨t', n₀, h⟩ := hJ t
  refine ⟨t', n₀, fun n hn hn' x X σ S₀ b₀ hC => ?_⟩
  have hp : ∀ i : Fin (deg H v), IsEdge H (prt v i).1 ∧ (prt v i).vtx = v ∧ pos (prt v i) = i :=
    fun i => prt_spec hv hH i.2
  have tl : ∀ {S : Set G} {g h : G}, Link (cay φ) S g h →
      Link (cay φ) {g | X * g ∈ S} (X⁻¹ * g) (X⁻¹ * h) := fun L =>
    link_tr X⁻¹ (fun y hy => by simpa using hy) L
  have tl' : ∀ {S : Set G} {g h : G}, Link (cay φ) S g h →
      Link (cay φ) {g | X⁻¹ * g ∈ S} (X * g) (X * h) := fun L =>
    link_tr X (fun y hy => by simpa using hy) L
  have one : ∀ g : G, dst φ X (X * g) = dst φ 1 g := fun g => by
    conv_lhs => rw [← mul_one X, mul_assoc, one_mul, dst_mul]
  have one' : ∀ g : G, dst φ 1 (X⁻¹ * g) = dst φ X g := fun g => by rw [dst_inv, mul_one]
  obtain ⟨ε, S', Ψ, hK⟩ := h n hn hn' (fun i => x (prt v i)) (fun i => σ (prt v i))
    (fun i τ => {g | X * g ∈ S₀ (prt v i) τ}) (fun i τ => X⁻¹ * b₀ (prt v i) τ) <| by
      refine ⟨fun i τ => ?_, fun i τ => ?_, fun i τ => ?_, fun i τ g hg hg' => ?_,
        fun i g hg h hh hg' => ?_, fun i τ g hg hg' α hα => ?_⟩
      · exact (hC.finite _ (hp i).1 (hp i).2.1 τ).preimage (mul_right_injective X).injOn
      · obtain ⟨α, h1, h2, h3⟩ := hC.link _ (hp i).1 (hp i).2.1 τ
        refine ⟨α, h1, h2, ?_⟩
        have := tl h3
        rwa [mul_assoc X, inv_mul_cancel_left] at this
      · rw [one']; exact hC.far _ (hp i).1 (hp i).2.1 τ
      · obtain ⟨m, h1, h2⟩ := hC.tube _ (hp i).1 (hp i).2.1 τ _ hg (by rwa [one])
        exact ⟨m, h1, by rwa [mul_assoc X, dst_mul] at h2⟩
      · have := hC.apart _ (hp i).1 (hp i).2.1 _ hg _ hh (by rwa [one])
        rwa [dst_mul] at this
      · have := hC.apart_term _ (hp i).1 (hp i).2.1 τ _ hg (by rwa [one]) α hα
        rwa [mul_assoc X, dst_mul] at this
  -- ports and numbers
  let e : ℕ → Bool := fun i => if h : i < deg H v then ε ⟨i, h⟩ else true
  have he : ∀ i : Fin (deg H v), e i = ε i := fun i => by simp [e]
  have num : ∀ p : Port, IsEdge H p.1 → p.vtx = v →
      ∃ i : Fin (deg H v), pos p = i ∧ prt v i = p := fun p h1 h2 =>
    ⟨⟨pos p, h2 ▸ pos_lt h1⟩, rfl, by subst h2; exact prt_pos h1⟩
  let Ψ' : ℕ → Set G := fun q => {g | ∃ i : Fin (deg H v), (i : ℕ) = q ∧ X⁻¹ * g ∈ Ψ i}
  let S₁ : Port → Bool → Set G := fun p τ =>
    {g | ∃ i : Fin (deg H v), pos p = i ∧ X⁻¹ * g ∈ S' i τ}
  have hΨ : ∀ i : Fin (deg H v), Ψ' i = {g | X⁻¹ * g ∈ Ψ i} := fun i => by
    ext g; constructor
    · rintro ⟨i', h1, h2⟩; rwa [Fin.ext h1] at h2
    · exact fun h => ⟨i, rfl, h⟩
  have hS₁ : ∀ (p : Port) (i : Fin (deg H v)), pos p = i → ∀ τ, S₁ p τ = {g | X⁻¹ * g ∈ S' i τ} := by
    intro p i h1 τ
    ext g; constructor
    · rintro ⟨i', h2, h3⟩; rwa [Fin.ext (h2.symm.trans h1)] at h3
    · exact fun h => ⟨i, h1, h⟩
  -- the ends of the tracks
  have ends : ∀ p : Port, ∀ τ, ∃ A : G, IsEdge H p.1 → p.vtx = v →
      A ∈ Ψ' (pc (deg H v) e (pos p) τ) ∧ Link (cay φ) (S₁ p τ) A (b₀ p τ) := by
    intro p τ
    by_cases h1 : IsEdge H p.1 ∧ p.vtx = v
    · obtain ⟨i, h3, h4⟩ := num p h1.1 h1.2
      obtain ⟨q, h5, h6⟩ := rot_eq i ε e he τ
      rw [h3, ← h5, hΨ, hS₁ p i h3]
      rcases h6 with ⟨rfl, rfl⟩ | ⟨h7, h8⟩
      · obtain ⟨α, h7, h8⟩ := hK.fst q
        refine ⟨X * α, fun _ _ => ⟨by simpa using h7, ?_⟩⟩
        have := tl' h8
        rwa [mul_inv_cancel_left, h4] at this
      · obtain ⟨α, h9, h10⟩ := hK.snd q
        rw [h7] at h8 h10
        rw [← h8] at h10
        refine ⟨X * α, fun _ _ => ⟨by simpa using h9, ?_⟩⟩
        have := tl' h10
        rwa [mul_inv_cancel_left, h4] at this
    · exact ⟨1, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose A hA using ends
  refine ⟨e, Ψ', S₁, A, ⟨fun p h1 h2 τ => ?_, fun p h1 h2 τ => (hA p τ h1 h2).1,
    fun p h1 h2 τ => (hA p τ h1 h2).2, ?_, ?_, ?_⟩⟩
  · obtain ⟨i, h3, h4⟩ := num p h1 h2
    rw [hS₁ p i h3]
    intro g hg
    have := hK.sub i τ hg
    simpa [h4] using this
  · rintro q g ⟨i, -, hg⟩
    rw [← one']; exact hK.ball i _ hg
  · rintro q g ⟨i, rfl, hg⟩ h ⟨i', h1, hh⟩
    obtain rfl := Fin.ext h1
    rw [hΨ]
    have := tl' (hK.conn i' _ hg _ hh)
    rwa [mul_inv_cancel_left, mul_inv_cancel_left] at this
  · -- a track with its connection lies in a piece
    have pc_piece : ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∀ τ, ∃ q : Fin (deg H v),
        (q : ℕ) = pc (deg H v) e (pos p) τ ∧
        ∀ g ∈ Ψ' (pc (deg H v) e (pos p) τ) ∪ S₁ p τ, X⁻¹ * g ∈ piece ε S' Ψ q := by
      intro p h1 h2 τ
      obtain ⟨i, h3, h4⟩ := num p h1 h2
      obtain ⟨q, h5, h6⟩ := rot_eq i ε e he τ
      refine ⟨q, by rw [h3, h5], ?_⟩
      rw [h3, ← h5, hΨ, hS₁ p i h3]
      rintro g (hg | hg)
      · exact Or.inl (Or.inl hg)
      · rcases h6 with ⟨rfl, rfl⟩ | ⟨h7, h8⟩
        · exact Or.inl (Or.inr hg)
        · right
          rw [← h8, h7]; exact hg
    intro p h1 h2 p' h1' h2' τ τ' hne g hg h hh hg' hh'
    obtain ⟨q, h3, h4⟩ := pc_piece p h1 h2 τ
    obtain ⟨q', h3', h4'⟩ := pc_piece p' h1' h2' τ'
    have := hK.apart q q' (fun h5 => hne (by rw [← h3, ← h3', h5])) _ (h4 g hg) _ (h4' h hh)
      (by rwa [one']) (by rwa [one'])
    rwa [dst_mul] at this

end Et0l.Assembly
