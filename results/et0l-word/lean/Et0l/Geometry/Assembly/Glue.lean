import Et0l.Geometry.Assembly.Slots
import Et0l.Geometry.Assembly.Pairs

/-!
# Gluing the vertices and the edges

Each track is shortened at both ends. This is done first at all vertices of even depth and then at
all vertices of odd depth. Each edge has one vertex of each kind.
-/

namespace Et0l.Assembly

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G} {H P : ℕ} {rank : Vtx → ℕ}

theorem exists_bound (H : ℕ) (g : Vtx → ℕ) : ∃ B, ∀ v : Vtx, v.length ≤ H → g v ≤ B := by
  obtain ⟨B, hB⟩ := ((List.finite_length_le Bool H).image g).bddAbove
  exact ⟨B, fun v hv => hB ⟨v, hv, rfl⟩⟩

/-- the depth is even -/
def even (v : Vtx) : Bool := decide (v.length % 2 = 0)

theorem even_vtx {c : Vtx} (hc : c ≠ []) (s : Bool) :
    even (Port.vtx (c, s)) = (if s then even c else !even c) := by
  obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hc
  cases s
  · simp only [even, Port.vtx, Bool.false_eq_true, ite_false, List.tail_cons, List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one v.length with h | h <;> simp [h, Nat.add_mod]
  · rfl

theorem origin_eq (F : Et0l.Families φ H P rank) (n : ℕ) (x : Port → Fin (n ^ P)) {c : Vtx}
    (hc : c ≠ []) :
    F.origin n x (Port.vtx (c, false)) * F.a (c, false) * F.U (c, false) n (x (c, false)) n =
      F.origin n x (Port.vtx (c, true)) * F.a (c, true) * F.U (c, true) n (x (c, true)) n := by
  obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hc
  simp only [Port.vtx, Bool.false_eq_true, ite_false, ite_true, List.tail_cons,
    Et0l.Families.origin, Et0l.Families.g]
  group

theorem glue (hφ : IsSymmGen φ) (hH : 1 ≤ H) (F : Et0l.Families φ H P rank) {f : Port → Fam G P}
    (hU : ∀ p n x i, F.U p n x i = (f p).U n x i) {R : Port → ℕ} {D : Port → Bool → Set G}
    {Q : Vtx → ℕ}
    (hJ : ∀ v : Vtx, v.length ≤ H → JOK φ (deg H v) (F.T (rank v)) (Q v) F.scales
      (fun i => R (prt v i)) (fun i => D (prt v i)) (fun i => F.a (prt v i)) fun i => f (prt v i))
    (hE : ∀ c, IsEdge H c → ∃ Rg ≤ F.R (max (rank c) (rank c.tail)), EOK φ F.scales Rg
      (1000 * F.T (min (rank c) (rank c.tail))) (fun s => 1000 * F.T (rank (Port.vtx (c, s))))
      (fun s => R (c, s)) (fun s => D (c, s)) fun s => f (c, s))
    (hfar : ∀ L, ∃ n₀, ∀ n ∈ F.scales, n₀ ≤ n → ∀ x, ∀ p : Port, IsEdge H p.1 →
      L < dst φ (F.origin n x p.vtx) (F.origin n x (Port.vtx (p.1, !p.2))))
    (hQ : ∀ v : Vtx, v.length ≤ H → 2 * Q v ≤ F.R (rank v))
    (ha : ∀ p : Port, IsEdge H p.1 → wlen φ (F.a p) ≤ Q p.vtx)
    (hR : ∀ p : Port, IsEdge H p.1 → R p ≤ F.R (rank p.vtx)) (t : ℕ) :
    ∃ n₀, ∀ n ∈ F.scales, n₀ ≤ n → ∀ x, ∃ t₁ e Ψ Z A, Pieces F n x t t₁ Q e Ψ Z A := by
  -- the constants
  obtain ⟨BQ, hBQ⟩ := exists_bound H Q
  obtain ⟨BT, hBT⟩ := exists_bound H fun v => F.T (rank v)
  obtain ⟨BR, hBR⟩ := exists_bound H fun v => F.R (rank v)
  set t₁ := t + BQ + BT
  have hJ' : ∀ v : Vtx, ∃ t' n₀, v.length ≤ H → ∀ n ∈ F.scales, n₀ ≤ n →
      ∀ (x : Port → Fin (n ^ P)) (X : G) σ S₀ b₀,
      Come φ H n t' (F.T (rank v)) v X R D F.a (fun p => (f p).U n (x p)) σ S₀ b₀ →
      ∃ e Ψ S₁ A, Joint φ H t₁ (F.T (rank v)) (Q v) v X S₀ b₀ e Ψ S₁ A := fun v => by
    by_cases hv : v.length ≤ H
    · obtain ⟨t', n₀, h⟩ := (hJ v hv).joint hH hv t₁
      exact ⟨t', n₀, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hv⟩
  choose t' n₁ hJ' using hJ'
  obtain ⟨t₂, ht₂⟩ := exists_bound H t'
  obtain ⟨m₁, hm₁⟩ := exists_bound H n₁
  have hE' : ∀ c, ∃ Rg n₀, IsEdge H c → Rg ≤ F.R (max (rank c) (rank c.tail)) ∧
      ∀ n ∈ F.scales, n₀ ≤ n → ∀ (x : Bool → Fin (n ^ P)) (y : Bool → G),
      y false * (f (c, false)).U n (x false) n = y true * (f (c, true)).U n (x true) n →
      ∃ σ T, Trk φ n (t₂ + t + BQ) Rg (1000 * F.T (min (rank c) (rank c.tail)))
        (fun s => 1000 * F.T (rank (Port.vtx (c, s)))) (fun s => R (c, s)) (fun s => D (c, s)) y
        (fun v => (f (c, v)).U n (x v)) σ T := fun c => by
    by_cases hc : IsEdge H c
    · obtain ⟨Rg, h1, h2⟩ := hE c hc
      obtain ⟨n₀, h3⟩ := h2 (t₂ + t + BQ)
      exact ⟨Rg, n₀, fun _ => ⟨h1, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hc⟩
  choose Rg n₂ hE' using hE'
  obtain ⟨m₂, hm₂⟩ := exists_bound H n₂
  obtain ⟨m₃, hm₃⟩ := hfar (t₁ + t₂ + 3 * BQ + BR + 2)
  refine ⟨m₁ + m₂ + m₃, fun n hn hn' x => ?_⟩
  set X := F.origin n x
  have far : ∀ p : Port, IsEdge H p.1 → t₁ + t₂ + 3 * BQ + BR + 2 <
      dst φ (X p.vtx) (X (Port.vtx (p.1, !p.2))) := hm₃ n hn (by omega) x
  -- the tracks of the edges
  have tracks : ∀ c, ∃ σ T, IsEdge H c → Trk φ n (t₂ + t + BQ) (Rg c)
      (1000 * F.T (min (rank c) (rank c.tail))) (fun s => 1000 * F.T (rank (Port.vtx (c, s))))
      (fun s => R (c, s)) (fun s => D (c, s)) (fun s => X (Port.vtx (c, s)) * F.a (c, s))
      (fun s => (f (c, s)).U n (x (c, s))) σ T := fun c => by
    by_cases hc : IsEdge H c
    · obtain ⟨σ, T, h⟩ := (hE' c hc).2 n hn (by have := hm₂ c hc.2; omega) (fun s => x (c, s))
        (fun s => X (Port.vtx (c, s)) * F.a (c, s)) (by
          simpa only [hU] using origin_eq F n x hc.1)
      exact ⟨σ, T, fun _ => h⟩
    · exact ⟨fun _ => true, fun _ => ∅, fun h => absurd h hc⟩
  choose σ T hT using tracks
  have termini : ∀ c τ, ∃ α : Bool → G, IsEdge H c → ∀ s, (α s ∈ D (c, s) (xor (σ c s) τ) ∧
      dst φ 1 (α s) ≤ R (c, s)) ∧ Link (cay φ) (T c τ) (X (Port.vtx (c, s)) * F.a (c, s) * α s)
        (X (Port.vtx (c, !s)) * F.a (c, !s) * α (!s)) := fun c τ => by
    by_cases hc : IsEdge H c
    · obtain ⟨α, h⟩ := (hT c hc).link τ
      exact ⟨α, fun _ => h⟩
    · exact ⟨fun _ => 1, fun h => absurd h hc⟩
  choose α hα using termini
  have move : ∀ (p : Port), IsEdge H p.1 → ∀ g, dst φ (X p.vtx * F.a p) g ≤ dst φ (X p.vtx) g + BQ := by
    intro p hp g
    have h1 := dst_tri hφ (X p.vtx * F.a p) (X p.vtx) g
    have h2 : dst φ (X p.vtx * F.a p) (X p.vtx) ≤ BQ := by
      rw [dst_comm hφ]; unfold dst; rw [inv_mul_cancel_left]
      exact (ha p hp).trans (hBQ _ (vtx_le hp))
    omega
  -- subsets of the tracks arrive at a vertex
  have come : ∀ v : Vtx, v.length ≤ H → ∀ (S₀ : Port → Bool → Set G) (b₀ : Port → Bool → G),
      (∀ p : Port, IsEdge H p.1 → ∀ τ, S₀ p τ ⊆ T p.1 τ ∧
        Link (cay φ) (S₀ p τ) (X p.vtx * F.a p * α p.1 τ p.2) (b₀ p τ) ∧
        dst φ (X (Port.vtx (p.1, !p.2))) (b₀ p τ) ≤ BQ + BR) →
      Come φ H n (t' v) (F.T (rank v)) v (X v) R D F.a (fun p => (f p).U n (x p))
        (fun p => σ p.1 p.2) S₀ b₀ := by
    intro v hv S₀ b₀ h
    have ht := ht₂ v hv
    refine ⟨fun p hp hv τ => ?_, fun p hp hv τ => ?_, fun p hp hv τ => ?_,
      fun p hp hv τ g hg hg' => ?_, fun p hp hv g hg h' hh hg' => ?_,
      fun p hp hv τ g hg hg' a ha' => ?_⟩ <;> subst hv
    · exact ((hT _ hp).finite τ).subset (h p hp τ).1
    · obtain ⟨⟨h1, h2⟩, -⟩ := hα p.1 τ hp p.2
      exact ⟨_, h1, h2, (h p hp τ).2.1⟩
    · have h1 := (h p hp τ).2.2
      have h2 := far p hp
      have h3 := dst_tri hφ (X p.vtx) (b₀ p τ) (X (Port.vtx (p.1, !p.2)))
      rw [dst_comm hφ (b₀ p τ)] at h3
      omega
    · refine (hT _ hp).tube_near τ p.2 g ((h p hp τ).1 hg) ?_
      have := move p hp g
      exact this.trans (by omega)
    · refine (hT _ hp).apart_near p.2 g ((h p hp false).1 hg) h' ((h p hp true).1 hh) ?_
      have := move p hp g
      exact this.trans (by omega)
    · refine (hT _ hp).apart_term τ p.2 g ((h p hp τ).1 hg) ?_ a ha'
      have := move p hp g
      exact this.trans (by omega)
  have run : ∀ (S₀ : Port → Bool → Set G) (b₀ : Port → Bool → G),
      (∀ p : Port, IsEdge H p.1 → ∀ τ, S₀ p τ ⊆ T p.1 τ ∧
        Link (cay φ) (S₀ p τ) (X p.vtx * F.a p * α p.1 τ p.2) (b₀ p τ) ∧
        dst φ (X (Port.vtx (p.1, !p.2))) (b₀ p τ) ≤ BQ + BR) →
      ∃ (e : Vtx → ℕ → Bool) (Ψ : Vtx → ℕ → Set G) (S₁ : Vtx → Port → Bool → Set G)
        (A : Vtx → Port → Bool → G), ∀ v : Vtx, v.length ≤ H →
        Joint φ H t₁ (F.T (rank v)) (Q v) v (X v) S₀ b₀ (e v) (Ψ v) (S₁ v) (A v) := by
    intro S₀ b₀ h
    have h1 : ∀ v : Vtx, ∃ e Ψ S₁ A, v.length ≤ H →
        Joint φ H t₁ (F.T (rank v)) (Q v) v (X v) S₀ b₀ e Ψ S₁ A := fun v => by
      by_cases hv : v.length ≤ H
      · obtain ⟨e, Ψ, S₁, A, h2⟩ := hJ' v hv n hn (by have := hm₁ v hv; omega) x _ _ _ _
          (come v hv S₀ b₀ h)
        exact ⟨e, Ψ, S₁, A, fun _ => h2⟩
      · exact ⟨fun _ => true, fun _ => ∅, fun _ _ => ∅, fun _ _ => 1, fun h => absurd h hv⟩
    choose e Ψ S₁ A h2 using h1
    exact ⟨e, Ψ, S₁, A, h2⟩
  -- first round
  obtain ⟨e₁, Ψ₁, S₁, A₁, j₁⟩ := run (fun p => T p.1)
    (fun p τ => X (Port.vtx (p.1, !p.2)) * F.a (p.1, !p.2) * α p.1 τ (!p.2))
    fun p hp τ => ⟨subset_rfl, (hα p.1 τ hp p.2).2, by
      have h1 : dst φ 1 (F.a (p.1, !p.2)) ≤ Q (Port.vtx (p.1, !p.2)) := by
        unfold dst; rw [inv_one, one_mul]; exact ha (p.1, !p.2) hp
      have h2 := hBQ _ (vtx_le (p := (p.1, !p.2)) hp)
      have h3 := (hα p.1 τ hp (!p.2)).1.2
      have h4 := hR (p.1, !p.2) hp
      have h5 := hBR _ (vtx_le (p := (p.1, !p.2)) hp)
      have h6 := dst_tri hφ (X (Port.vtx (p.1, !p.2))) (X (Port.vtx (p.1, !p.2)) * F.a (p.1, !p.2))
        (X (Port.vtx (p.1, !p.2)) * F.a (p.1, !p.2) * α p.1 τ (!p.2))
      have h7 := dst_mul (φ := φ) (X (Port.vtx (p.1, !p.2))) 1 (F.a (p.1, !p.2))
      have h8 := dst_mul (φ := φ) (X (Port.vtx (p.1, !p.2)) * F.a (p.1, !p.2)) 1 (α p.1 τ (!p.2))
      rw [mul_one] at h7 h8
      omega⟩
  -- second round
  obtain ⟨e₂, Ψ₂, S₂, A₂, j₂⟩ := run (fun p => S₁ (Port.vtx (p.1, !p.2)) (p.1, !p.2))
    (fun p => A₁ (Port.vtx (p.1, !p.2)) (p.1, !p.2))
    fun p hp τ => by
      have hv := vtx_le (p := (p.1, !p.2)) hp
      refine ⟨(j₁ _ hv).sub (p.1, !p.2) hp rfl τ, ?_, ?_⟩
      · have := ((j₁ _ hv).link (p.1, !p.2) hp rfl τ).symm
        simpa only [Bool.not_not] using this
      · have h1 := (j₁ _ hv).ball _ _ ((j₁ _ hv).mem (p.1, !p.2) hp rfl τ)
        have h2 := hBQ _ hv
        omega
  -- the parts of the two rounds
  let e : Vtx → ℕ → Bool := fun v => if even v then e₁ v else e₂ v
  let Ψ : Vtx → ℕ → Set G := fun v => if even v then Ψ₁ v else Ψ₂ v
  let A : Port → Bool → G := fun p => if even p.vtx then A₁ p.vtx p else A₂ p.vtx p
  let od : Vtx → Bool := fun c => !even c
  let Z : Vtx → Bool → Set G := fun c => S₂ (Port.vtx (c, od c)) (c, od c)
  have hod : ∀ c, IsEdge H c → even (Port.vtx (c, od c)) = false ∧
      even (Port.vtx (c, !od c)) = true := fun c hc => by
    rw [even_vtx hc.1, even_vtx hc.1]
    cases h : even c <;> simp [od, h]
  have hZ₁ : ∀ c, IsEdge H c → ∀ τ, Z c τ ⊆ S₁ (Port.vtx (c, !od c)) (c, !od c) τ := fun c hc =>
    (j₂ _ (vtx_le (p := (c, od c)) hc)).sub (c, od c) hc rfl
  have hZ : ∀ c, IsEdge H c → ∀ τ, Z c τ ⊆ T c τ := fun c hc τ => (hZ₁ c hc τ).trans
    ((j₁ _ (vtx_le (p := (c, !od c)) hc)).sub (c, !od c) hc rfl τ)
  -- one statement for both kinds of vertices
  have joint : ∀ v : Vtx, v.length ≤ H → ∃ S₀ b₀ S₁, Joint φ H t₁ (F.T (rank v)) (Q v) v (X v) S₀ b₀
      (e v) (Ψ v) S₁ A ∧ ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∀ τ, Z p.1 τ ⊆ S₁ p τ := by
    intro v hv
    have side : ∀ p : Port, IsEdge H p.1 → p.2 = (if even p.vtx then !od p.1 else od p.1) := by
      rintro ⟨c, s⟩ hp
      simp only [od]
      rw [even_vtx hp.1]
      cases s <;> cases even c <;> simp
    have conv : ∀ {S₀ b₀ e' Ψ' S' A'}, Joint φ H t₁ (F.T (rank v)) (Q v) v (X v) S₀ b₀ e' Ψ' S' A' →
        (∀ p : Port, p.vtx = v → A p = A' p) →
        Joint φ H t₁ (F.T (rank v)) (Q v) v (X v) S₀ b₀ e' Ψ' S' A := fun h1 h2 =>
      ⟨h1.sub, fun p hp hv τ => by rw [h2 p hv]; exact h1.mem p hp hv τ,
        fun p hp hv τ => by rw [h2 p hv]; exact h1.link p hp hv τ, h1.ball, h1.conn, h1.apart⟩
    cases hev : even v
    · rw [show e v = e₂ v by simp [e, hev], show Ψ v = Ψ₂ v by simp [Ψ, hev]]
      refine ⟨_, _, _, conv (j₂ v hv) fun p hp => by simp [A, hp, hev], fun p hp hv τ => ?_⟩
      have h1 := side p hp
      subst hv
      rw [hev] at h1
      have h2 : (p.1, od p.1) = p := Prod.ext rfl h1.symm
      change S₂ (Port.vtx (p.1, od p.1)) (p.1, od p.1) τ ⊆ _
      rw [h2]
    · rw [show e v = e₁ v by simp [e, hev], show Ψ v = Ψ₁ v by simp [Ψ, hev]]
      refine ⟨_, _, _, conv (j₁ v hv) fun p hp => by simp [A, hp, hev], fun p hp hv τ => ?_⟩
      have h1 := side p hp
      subst hv
      rw [hev] at h1
      have h2 : (p.1, !od p.1) = p := Prod.ext rfl h1.symm
      have := hZ₁ p.1 hp τ
      rwa [h2] at this
  choose! S₀ b₀ S₃ jn hS₃ using joint
  have half1 : ∀ p : Port, ∀ m, F.half n x p m 1 = X p.vtx * F.a p * (f p).U n (x p) m := fun p m => by
    unfold Et0l.Families.half; rw [mul_one, hU]
  refine ⟨t₁, e, Ψ, Z, A, ⟨by omega, fun v hv => ?_, hQ, ha, fun p hp => ?_, fun p hp τ =>
    (jn _ (vtx_le hp)).mem p hp rfl τ, fun c hc τ => ?_, fun v hv => (jn v hv).ball,
    fun v hv => (jn v hv).conn, fun c hc τ g hg => ?_, fun p hp τ g hg hg' => ?_,
    fun p hp p' hp' hv τ τ' hne g hg h hh hg' hh' => ?_, fun c hc hl τ g hg h hh => ?_⟩⟩
  · have := hBQ v hv
    have := hBT v hv
    omega
  · have := far p hp
    have := hBQ _ (vtx_le hp)
    have := hBQ _ (vtx_le (p := (p.1, !p.2)) hp)
    change _ ≤ dst φ (X _) (X _)
    omega
  · have h1 := (j₂ _ (vtx_le (p := (c, od c)) hc)).link (c, od c) hc rfl τ
    have h2 : A (c, od c) = A₂ (Port.vtx (c, od c)) (c, od c) := by simp [A, (hod c hc).1]
    have h3 : A (c, !od c) = A₁ (Port.vtx (c, !od c)) (c, !od c) := by simp [A, (hod c hc).2]
    simp only [← h2, ← h3] at h1
    change Link (cay φ) (Z c τ) _ _ at h1
    revert h1
    cases od c
    exacts [id, Link.symm]
  · obtain ⟨s, m, h1, h2⟩ := (hT c hc).tube τ g (hZ c hc τ hg)
    exact ⟨s, m, h1, by rw [half1]; exact h2.trans (hE' c hc).1⟩
  · obtain ⟨m, h1, h2⟩ := (hT _ hp).tube_near τ p.2 g (hZ _ hp τ hg) (by
      have := move p hp g
      exact this.trans (by change dst φ (X _) g ≤ t at hg'; omega))
    exact ⟨m, h1, by rw [half1]; exact h2.trans (hR p hp)⟩
  · have h1 := vtx_le hp
    refine (jn _ h1).apart p hp rfl p' hp' hv.symm τ τ' (by rw [hv] at hne ⊢; exact hne) g ?_ h ?_
      hg' hh'
    · exact hg.imp id fun h2 => hS₃ _ h1 p hp rfl τ h2
    · refine hh.imp (fun h2 => ?_) fun h2 => hS₃ _ h1 p' hp' hv.symm τ' h2
      unfold At at h2
      rwa [← hv] at h2
  · have key : ∀ g ∈ Z c false, ∀ h ∈ Z c true, F.T (min (rank c) (rank c.tail)) < dst φ g h :=
      fun g hg h hh => by
        have := (hT c hc).apart g (hZ c hc _ hg) h (hZ c hc _ hh)
        omega
    cases τ
    · exact key g hg h hh
    · rw [dst_comm hφ]; exact key h hh g hg

end Et0l.Assembly
