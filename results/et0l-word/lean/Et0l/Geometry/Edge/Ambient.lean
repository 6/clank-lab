import Et0l.Geometry.Edge.Statement

/-!
# The ambient graph of an edge

The core has two sides, `A v ∪ h v` for `v : Bool`. The ambient graph consists of the
neighborhoods of radius `ρ` of the two sides, glued along the set `O` of points close to both
halves. A vertex is a group element with a side, and points of `O` have the side `false`.
-/

namespace Et0l.Edge

variable {G : Type} [Group G] {k : ℕ}

section Defs
variable (φ : Fin k → G) (A h : Bool → Set G) (ρ : ℕ)

def side (v : Bool) : Set G := Nb φ ρ (A v ∪ h v)
def glue : Set G := {g | ∀ v, g ∈ Nb φ ρ (h v)}
def Vt : Type := {p : G × Bool // p.1 ∈ side φ A h ρ p.2 ∧ (p.1 ∈ glue φ h ρ → p.2 = false)}

variable {φ A h ρ}
/-- the group element -/
def Vt.g (p : Vt φ A h ρ) : G := p.1.1
/-- the side -/
def Vt.b (p : Vt φ A h ρ) : Bool := p.1.2
/-- `p` belongs to the side `v` -/
def Vt.In (v : Bool) (p : Vt φ A h ρ) : Prop := p.b = v ∨ p.g ∈ glue φ h ρ
variable (φ A h ρ)

def amb : SimpleGraph (Vt φ A h ρ) where
  Adj p q := (cay φ).Adj p.g q.g ∧ (p.b = q.b ∨ p.g ∈ glue φ h ρ ∨ q.g ∈ glue φ h ρ)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rcases h.2 with h | h | h <;> simp [h]⟩⟩
  loopless := ⟨fun p h => h.1.ne rfl⟩

end Defs

variable {φ : Fin k → G} {A h : Bool → Set G} {ρ : ℕ}

theorem Vt.g_mem (p : Vt φ A h ρ) : p.g ∈ side φ A h ρ p.b := p.2.1

theorem Vt.b_of (p : Vt φ A h ρ) (hp : p.g ∈ glue φ h ρ) : p.b = false := p.2.2 hp

theorem glue_sub (v : Bool) : glue φ h ρ ⊆ side φ A h ρ v :=
  fun _ hg => Nb.mono le_rfl Set.subset_union_right (hg v)

theorem Vt.g_side {v : Bool} {p : Vt φ A h ρ} (hp : p.In v) : p.g ∈ side φ A h ρ v := by
  rcases hp with hp | hp
  · rw [← hp]; exact p.g_mem
  · exact glue_sub v hp

theorem exists_pt {v : Bool} {g : G} (hg : g ∈ side φ A h ρ v) :
    ∃ p : Vt φ A h ρ, p.g = g ∧ p.In v := by
  by_cases h : g ∈ glue φ h ρ
  · exact ⟨⟨(g, false), glue_sub _ h, fun _ => rfl⟩, rfl, .inr h⟩
  · exact ⟨⟨(g, v), hg, fun h' => (h h').elim⟩, rfl, .inl rfl⟩

theorem Vt.ext' {p q : Vt φ A h ρ} (h1 : p.g = q.g) (h2 : p.b = q.b) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

theorem Vt.In.unique {v : Bool} {p q : Vt φ A h ρ} (hp : p.In v) (hq : q.In v) (e : p.g = q.g) :
    p = q := by
  refine Vt.ext' e ?_
  by_cases h : p.g ∈ glue φ h ρ
  · rw [p.b_of h, q.b_of (e ▸ h)]
  · rcases hp with hp | hp
    · rcases hq with hq | hq
      · rw [hp, hq]
      · exact (h (e ▸ hq)).elim
    · exact (h hp).elim

theorem adj_of_In {v : Bool} {p q : Vt φ A h ρ} (hp : p.In v) (hq : q.In v)
    (e : (cay φ).Adj p.g q.g) : (amb φ A h ρ).Adj p q := by
  refine ⟨e, ?_⟩
  rcases hp with hp | hp
  · rcases hq with hq | hq
    · exact .inl (hp.trans hq.symm)
    · exact .inr (.inr hq)
  · exact .inr (.inl hp)

/-- A walk inside one side lifts. -/
theorem lift_walk {v : Bool} {g g' : G} (w : (cay φ).Walk g g')
    (hw : ∀ x ∈ w.support, x ∈ side φ A h ρ v) : ∀ {p q : Vt φ A h ρ}, p.g = g → p.In v →
    q.g = g' → q.In v → ∃ w' : (amb φ A h ρ).Walk p q, w'.length = w.length ∧
      ∀ x ∈ w'.support, x.In v ∧ x.g ∈ w.support := by
  induction w with
  | nil =>
    intro p q hp hp' hq hq'
    obtain rfl := hp'.unique hq' (hp.trans hq.symm)
    exact ⟨.nil, rfl, fun x hx => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst hx; exact ⟨hp', by simp [hp]⟩⟩
  | @cons a c b e w ih =>
    intro p q hp hp' hq hq'
    obtain ⟨r, hr, hr'⟩ := exists_pt (hw c (by simp))
    obtain ⟨w', h1, h2⟩ := ih (fun x hx => hw x (by simp [hx])) hr hr' hq hq'
    refine ⟨.cons (adj_of_In hp' hr' (by rw [hp, hr]; exact e)) w', by simp [h1], fun x hx => ?_⟩
    rcases List.mem_cons.1 (by simpa using hx) with rfl | hx
    · exact ⟨hp', by simp [hp]⟩
    · exact ⟨(h2 x hx).1, by simp [(h2 x hx).2]⟩

theorem lift_link {v : Bool} {S : Set G} {p q : Vt φ A h ρ} (H : Link (cay φ) S p.g q.g)
    (hS : S ⊆ side φ A h ρ v) (hp : p.In v) (hq : q.In v) :
    Link (amb φ A h ρ) {x | x.In v ∧ x.g ∈ S} p q := by
  obtain ⟨w, hw⟩ := H
  obtain ⟨w', _, h2⟩ := lift_walk w (fun x hx => hS (hw x hx)) rfl hp rfl hq
  exact ⟨w', fun x hx => ⟨(h2 x hx).1, hw _ (h2 x hx).2⟩⟩

variable (hφ : IsSymmGen φ)
include hφ

theorem dst_le_amb {p q : Vt φ A h ρ} (w : (amb φ A h ρ).Walk p q) :
    dst φ p.g q.g ≤ w.length := by
  induction w with
  | nil => simp [dst_self]
  | @cons a b c e w ih =>
    have := dst_tri hφ a.g b.g c.g
    have := ((cay_adj hφ).1 e.1).2
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Close points of one side near the core are joined by a short walk. -/
theorem lift_near {v : Bool} {p q : Vt φ A h ρ} (hp : p.In v) (hq : q.In v) {m : ℕ}
    (hm : p.g ∈ Nb φ m (A v ∪ h v)) (hd : m + dst φ p.g q.g ≤ ρ) :
    ∃ w : (amb φ A h ρ).Walk p q, w.length ≤ dst φ p.g q.g ∧
      ∀ x ∈ w.support, x.In v ∧ dst φ p.g x.g ≤ dst φ p.g q.g := by
  classical
  obtain ⟨w, hw⟩ := exists_walk hφ p.g q.g
  have h1 : ∀ x ∈ w.support, dst φ p.g x ≤ dst φ p.g q.g := fun x hx =>
    (dst_le_length hφ (w.takeUntil x hx)).trans ((w.length_takeUntil_le_length hx).trans hw)
  obtain ⟨w', h2, h3⟩ := lift_walk (v := v) w
    (fun x hx => Nb.mono hd le_rfl (Nb.step hφ hm (h1 x hx))) rfl hp rfl hq
  exact ⟨w', h2 ▸ hw, fun x hx => ⟨(h3 x hx).1, h1 _ (h3 x hx).2⟩⟩

/-- Points of different sides close to the halves and to each other lie on one side. -/
theorem In_of_near {v v' : Bool} {p q : Vt φ A h ρ} {m : ℕ} (hp : p.g ∈ Nb φ m (h v))
    (hq : q.In v') (hq' : q.g ∈ Nb φ m (h v')) (hd : m + dst φ p.g q.g ≤ ρ) : q.In v := by
  by_cases e : v' = v
  · exact e ▸ hq
  · refine .inr fun b => ?_
    have h1 : q.g ∈ Nb φ ρ (h v) := Nb.mono hd le_rfl (Nb.step hφ hp le_rfl)
    have h2 : q.g ∈ Nb φ ρ (h v') := Nb.mono (by omega) le_rfl hq'
    cases b <;> cases v <;> cases v' <;> simp_all

/-- The facts about the core that hold for large `n`. -/
structure Core (φ : Fin k → G) (l : Bool → ℕ) (A h : Bool → Set G) (y : Bool → G) (z : G)
    (ρ Dc : ℕ) : Prop where
  y_A : ∀ v, y v ∈ A v
  y_h : ∀ v, y v ∈ h v
  z_h : ∀ v, z ∈ h v
  A_conn : ∀ v, ∀ g ∈ A v, Link (cay φ) (A v) (y v) g
  h_conn : ∀ v, ∀ g ∈ h v, Link (cay φ) (Nb φ (l v) (h v)) (y v) g
  l_le : ∀ v, l v ≤ ρ
  /-- the pieces `A v` are far from the place where the sides are glued -/
  far : ∀ v, ∀ a ∈ A v, ∀ g ∈ glue φ h ρ, Dc < dst φ a g

variable {l : Bool → ℕ} {y : Bool → G} {z : G} {Dc : ℕ} (C : Core φ l A h y z ρ Dc)
include C

omit hφ in
theorem Core.z_glue : z ∈ glue φ h ρ := fun v => sub_Nb _ _ (C.z_h v)

/-- Near `A v` the walk stays on the side `v`. -/
theorem Core.stay {v : Bool} {a : G} (ha : a ∈ A v) {p q : Vt φ A h ρ}
    (w : (amb φ A h ρ).Walk p q) (hp : p.b = v) (hd : dst φ a p.g + w.length ≤ Dc) :
    ∀ x ∈ w.support, x.b = v ∧ x.g ∉ glue φ h ρ ∧ dst φ a x.g ≤ dst φ a p.g + w.length := by
  have ng : ∀ x : Vt φ A h ρ, dst φ a x.g ≤ Dc → x.g ∉ glue φ h ρ := fun x hx hg =>
    absurd (C.far v a ha _ hg) (by omega)
  induction w with
  | nil =>
    intro x hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨hp, ng _ (by simpa using hd), by simp⟩
  | @cons p c q e w ih =>
    simp only [SimpleGraph.Walk.length_cons] at hd ⊢
    have h1 := dst_tri hφ a p.g c.g
    have h2 := ((cay_adj hφ).1 e.1).2
    have h3 := ng p (by omega)
    have h4 := ng c (by omega)
    have h5 : c.b = v := by
      rcases e.2 with e | e | e
      · rw [← e, hp]
      · exact (h3 e).elim
      · exact (h4 e).elim
    intro x hx
    rcases List.mem_cons.1 (by simpa using hx) with rfl | hx
    · exact ⟨hp, h3, by omega⟩
    · obtain ⟨h6, h7, h8⟩ := ih h5 (by omega) x hx
      exact ⟨h6, h7, by omega⟩

/-- Every point is joined to the point `z`. -/
theorem Core.link_z (p zz : Vt φ A h ρ) (hz : zz.g = z) : (amb φ A h ρ).Reachable p zz := by
  obtain ⟨c, hc, hd⟩ := p.g_mem
  have hzz : ∀ v, zz.In v := fun v => .inr (hz ▸ C.z_glue)
  have hs : ∀ S, S ⊆ side φ A h ρ p.b → Link (cay φ) S p.g zz.g →
      (amb φ A h ρ).Reachable p zz := fun S hS H =>
    let ⟨w, _⟩ := lift_link H hS (.inl rfl) (hzz _)
    ⟨w⟩
  refine hs (side φ A h ρ p.b) le_rfl ?_
  have h1 : Link (cay φ) (side φ A h ρ p.b) p.g c := by
    refine (link_dst hφ c p.g).symm.mono ?_
    exact fun x hx => ⟨c, hc, hx.1.trans hd⟩
  have hA : A p.b ⊆ side φ A h ρ p.b := fun x hx => sub_Nb _ _ (.inl hx)
  have hh : Nb φ (l p.b) (h p.b) ⊆ side φ A h ρ p.b := Nb.mono (C.l_le _) Set.subset_union_right
  have h2 : Link (cay φ) (side φ A h ρ p.b) (y p.b) c := by
    rcases hc with hc | hc
    · exact (C.A_conn _ c hc).mono hA
    · exact (C.h_conn _ c hc).mono hh
  rw [hz]
  exact h1.trans (h2.symm.trans ((C.h_conn _ z (C.z_h _)).mono hh))

theorem Core.connected : (amb φ A h ρ).Connected := by
  obtain ⟨zz, hz, _⟩ := exists_pt (φ := φ) (A := A) (h := h) (ρ := ρ) (v := false)
    (glue_sub _ C.z_glue)
  have : Nonempty (Vt φ A h ρ) := ⟨zz⟩
  exact ⟨fun p q => (C.link_z hφ p zz hz).trans (C.link_z hφ q zz hz).symm⟩

end Et0l.Edge
