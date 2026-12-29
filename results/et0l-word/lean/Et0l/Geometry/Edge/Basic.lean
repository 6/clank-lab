import Et0l.Geometry.Cayley
import Et0l.Geometry.Families.Ball

/-!
# Distances, neighborhoods and links in a Cayley graph

`Link Y S a b` says that `a` and `b` are joined by a walk of `Y` with all vertices in `S`.
The last theorem bounds detours around a ball.
-/

namespace Et0l.Edge

open Et0l.Families

/-! ## Links in a graph -/

section Link
variable {V W : Type} {Y : SimpleGraph V} {S T : Set V} {a b c : V}

def Link (Y : SimpleGraph V) (S : Set V) (a b : V) : Prop :=
  ∃ w : Y.Walk a b, ∀ x ∈ w.support, x ∈ S

theorem Link.refl (h : a ∈ S) : Link Y S a a := ⟨.nil, by simpa using h⟩

theorem Link.symm (h : Link Y S a b) : Link Y S b a := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, fun x hx => hw x (by simpa using hx)⟩

theorem Link.trans (h : Link Y S a b) (h' : Link Y S b c) : Link Y S a c := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  refine ⟨w.append w', fun x hx => ?_⟩
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hx with h | h
  · exact hw x h
  · exact hw' x h

theorem Link.mono (hST : S ⊆ T) (h : Link Y S a b) : Link Y T a b := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun x hx => hST (hw x hx)⟩

theorem Link.left (h : Link Y S a b) : a ∈ S := by
  obtain ⟨w, hw⟩ := h
  exact hw a w.start_mem_support

theorem Link.right (h : Link Y S a b) : b ∈ S := h.symm.left

theorem Link.cons (h : Y.Adj a b) (ha : a ∈ S) (h' : Link Y S b c) : Link Y S a c := by
  obtain ⟨w, hw⟩ := h'
  refine ⟨.cons h w, fun x hx => ?_⟩
  rcases List.mem_cons.1 (by simpa using hx) with rfl | hx
  · exact ha
  · exact hw x hx

/-- Each vertex of a walk is linked to its start inside the walk. -/
theorem link_of_mem (w : Y.Walk a b) {x : V} (hx : x ∈ w.support) :
    Link Y {y | y ∈ w.support} a x := by
  classical
  exact ⟨w.takeUntil x hx, fun y hy => w.support_takeUntil_subset_support hx hy⟩

theorem connected_induce (h : ∀ x ∈ S, ∀ y ∈ S, Link Y S x y) (hS : S.Nonempty) :
    (Y.induce S).Connected := by
  have : Nonempty S := hS.to_subtype
  refine ⟨fun x y => ?_⟩
  obtain ⟨w, hw⟩ := h x x.2 y y.2
  exact ⟨w.induce S hw⟩

/-- A walk that starts outside `B` and meets `B` has a last vertex before `B`. -/
theorem exists_before {B : Set V} (w : Y.Walk a b) (ha : a ∉ B) (hw : ∃ x ∈ w.support, x ∈ B) :
    ∃ u x, Y.Adj u x ∧ x ∈ B ∧ Link Y {y | y ∈ w.support ∧ y ∉ B} a u := by
  induction w with
  | nil =>
    obtain ⟨x, hx, hB⟩ := hw
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact (ha (hx ▸ hB)).elim
  | @cons a c b h w ih =>
    by_cases hc : c ∈ B
    · exact ⟨a, c, h, hc, .refl ⟨by simp, ha⟩⟩
    · obtain ⟨x, hx, hB⟩ := hw
      have hx' : x ∈ w.support := by
        rcases List.mem_cons.1 (by simpa using hx) with rfl | hx
        · exact (ha hB).elim
        · exact hx
      obtain ⟨u, x', h1, h2, h3⟩ := ih hc ⟨x, hx', hB⟩
      refine ⟨u, x', h1, h2, .cons h ⟨by simp, ha⟩ (h3.mono ?_)⟩
      rintro y ⟨hy, hy'⟩
      exact ⟨by simp [hy], hy'⟩

end Link

/-! ## The Cayley graph -/

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-- The distance in the Cayley graph. -/
noncomputable def dst (φ : Fin k → G) (g h : G) : ℕ := wlen φ (g⁻¹ * h)

theorem dst_self (g : G) : dst φ g g = 0 := by simp [dst, wlen_one]

theorem dst_comm (hφ : IsSymmGen φ) (g h : G) : dst φ g h = dst φ h g := by
  rw [dst, ← wlen_inv hφ]; simp [dst]

theorem dst_tri (hφ : IsSymmGen φ) (a b c : G) : dst φ a c ≤ dst φ a b + dst φ b c := by
  have := wlen_mul hφ (a⁻¹ * b) (b⁻¹ * c)
  simpa [dst, mul_assoc] using this

theorem dst_mul (x g h : G) : dst φ (x * g) (x * h) = dst φ g h := by
  simp [dst, mul_assoc]

theorem dst_eq_zero (hφ : IsSymmGen φ) {g h : G} (H : dst φ g h = 0) : g = h := by
  obtain ⟨w, h1, h2⟩ := wlen_spec hφ (g⁻¹ * h)
  rw [show wlen φ (g⁻¹ * h) = 0 from H, List.length_eq_zero_iff] at h1
  subst h1
  exact (inv_mul_eq_one.1 (by simpa [eval] using h2.symm))

/-- The Cayley graph. -/
def cay (φ : Fin k → G) : SimpleGraph G where
  Adj g h := g ≠ h ∧ (dst φ g h ≤ 1 ∨ dst φ h g ≤ 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem cay_adj (hφ : IsSymmGen φ) {g h : G} : (cay φ).Adj g h ↔ g ≠ h ∧ dst φ g h ≤ 1 := by
  simp [cay, dst_comm hφ h g]

theorem dst_gen (g : G) (a : Fin k) : dst φ g (g * φ a) ≤ 1 := by
  simpa [dst, eval] using wlen_le_of_eval (φ := φ) [a]

theorem dst_le_length (hφ : IsSymmGen φ) {g h : G} (w : (cay φ).Walk g h) :
    dst φ g h ≤ w.length := by
  induction w with
  | nil => simp [dst_self]
  | @cons a b c h w ih =>
    have := dst_tri hφ a b c
    have := ((cay_adj hφ).1 h).2
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem exists_walk_word (hφ : IsSymmGen φ) (l : List (Fin k)) : ∀ g : G,
    ∃ w : (cay φ).Walk g (g * eval φ l), w.length ≤ l.length := by
  induction l with
  | nil => intro g; exact ⟨(SimpleGraph.Walk.nil).copy rfl (by simp [eval]), by simp⟩
  | cons a l ih =>
    intro g
    obtain ⟨w, hw⟩ := ih (g * φ a)
    have e : g * φ a * eval φ l = g * eval φ (a :: l) := by simp [eval, mul_assoc]
    by_cases h : g = g * φ a
    · exact ⟨w.copy h.symm e, by simpa using hw.trans (Nat.le_succ _)⟩
    · exact ⟨.cons ((cay_adj hφ).2 ⟨h, dst_gen g a⟩) (w.copy rfl e), by simpa using hw⟩

theorem exists_walk (hφ : IsSymmGen φ) (g h : G) :
    ∃ w : (cay φ).Walk g h, w.length ≤ dst φ g h := by
  obtain ⟨l, h1, h2⟩ := wlen_spec hφ (g⁻¹ * h)
  obtain ⟨w, hw⟩ := exists_walk_word hφ l g
  exact ⟨w.copy rfl (by simp [h2]), by simpa [dst, ← h1] using hw⟩

/-- A shortest walk between two points. -/
theorem link_dst (hφ : IsSymmGen φ) (g h : G) :
    Link (cay φ) {x | dst φ g x ≤ dst φ g h ∧ dst φ x h ≤ dst φ g h} g h := by
  classical
  obtain ⟨w, hw⟩ := exists_walk hφ g h
  refine ⟨w, fun x hx => ⟨?_, ?_⟩⟩
  · exact (dst_le_length hφ (w.takeUntil x hx)).trans
      ((w.length_takeUntil_le_length hx).trans hw)
  · exact (dst_le_length hφ (w.dropUntil x hx)).trans
      ((w.length_dropUntil_le_length hx).trans hw)

/-- The neighborhood of radius `r` of a set. -/
def Nb (φ : Fin k → G) (r : ℕ) (S : Set G) : Set G := {g | ∃ a ∈ S, dst φ a g ≤ r}

theorem Nb.mono {r r' : ℕ} (h : r ≤ r') {S S' : Set G} (hS : S ⊆ S') : Nb φ r S ⊆ Nb φ r' S' :=
  fun _ ⟨a, ha, h'⟩ => ⟨a, hS ha, h'.trans h⟩

theorem sub_Nb (r : ℕ) (S : Set G) : S ⊆ Nb φ r S := fun g hg => ⟨g, hg, by simp [dst_self]⟩

theorem Nb.step (hφ : IsSymmGen φ) {r d : ℕ} {S : Set G} {g h : G} (hg : g ∈ Nb φ r S)
    (h' : dst φ g h ≤ d) : h ∈ Nb φ (r + d) S := by
  obtain ⟨a, ha, h1⟩ := hg
  exact ⟨a, ha, (dst_tri hφ a g h).trans (by omega)⟩

theorem finite_dst (hφ : IsSymmGen φ) (x : G) (r : ℕ) : {g | dst φ x g ≤ r}.Finite := by
  refine ((ball φ r).finite_toSet.image fun g => x * g).subset fun g hg => ?_
  exact ⟨x⁻¹ * g, (mem_ball hφ).2 hg, by simp⟩

theorem link_of_joined (hφ : IsSymmGen φ) {x g h : G} {r : ℕ} (H : Joined φ x r g h)
    (hg : r < dst φ x g) : Link (cay φ) {y | r < dst φ x y} g h := by
  induction H with
  | refl => exact .refl hg
  | @tail b c _ h2 ih =>
    obtain ⟨h1, h2, a, rfl⟩ := h2
    by_cases e : b = b * φ a
    · rw [← e]; exact ih
    · exact ih.trans (.cons ((cay_adj hφ).2 ⟨e, dst_gen b a⟩) h1 (.refl h2))

/-- Detours around a ball of radius `r` stay in a ball of radius `b r`. -/
theorem exists_detour (hφ : IsSymmGen φ) : ∃ b : ℕ → ℕ, Monotone b ∧ ∀ r x u u',
    dst φ x u ≤ r + 1 → dst φ x u' ≤ r + 1 → Link (cay φ) {y | r < dst φ x y} u u' →
    Link (cay φ) {y | r < dst φ x y ∧ dst φ x y ≤ b r} u u' := by
  classical
  have main : ∀ r, ∃ b, ∀ x u u', dst φ x u ≤ r + 1 → dst φ x u' ≤ r + 1 →
      Link (cay φ) {y | r < dst φ x y} u u' →
      Link (cay φ) {y | r < dst φ x y ∧ dst φ x y ≤ b} u u' := by
    intro r
    have tr : ∀ (x : G) (S T : Set G), (∀ y ∈ S, x * y ∈ T) → ∀ u u', Link (cay φ) S u u' →
        Link (cay φ) T (x * u) (x * u') := by
      rintro x S T hST u u' ⟨w, hw⟩
      let f : cay φ →g cay φ := ⟨fun g => x * g, fun {a b} h =>
        ⟨fun e => h.1 (mul_left_cancel e), by simpa [dst_mul] using h.2⟩⟩
      refine ⟨w.map f, fun y hy => ?_⟩
      rw [SimpleGraph.Walk.support_map] at hy
      obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
      exact hST _ (hw y' hy')
    have one : ∀ u u' : G, ∃ b, Link (cay φ) {y | r < dst φ 1 y} u u' →
        Link (cay φ) {y | r < dst φ 1 y ∧ dst φ 1 y ≤ b} u u' := by
      intro u u'
      by_cases h : Link (cay φ) {y | r < dst φ 1 y} u u'
      · obtain ⟨w, hw⟩ := h
        refine ⟨w.support.toFinset.sup (dst φ 1), fun _ => ⟨w, fun y hy => ⟨hw y hy, ?_⟩⟩⟩
        exact Finset.le_sup (f := dst φ 1) (List.mem_toFinset.2 hy)
      · exact ⟨0, fun h' => (h h').elim⟩
    choose b hb using one
    let F := (finite_dst hφ (1 : G) (r + 1)).toFinset
    refine ⟨(F ×ˢ F).sup fun x => b x.1 x.2, fun x u u' hu hu' h => ?_⟩
    have e : ∀ y, dst φ 1 (x⁻¹ * y) = dst φ x y := fun y => by
      rw [← dst_mul x 1]; simp
    have h1 := hb (x⁻¹ * u) (x⁻¹ * u') (tr x⁻¹ _ _ (fun y hy => by simpa [e] using hy) _ _ h)
    have hF : (x⁻¹ * u, x⁻¹ * u') ∈ F ×ˢ F := by simp [F, e, hu, hu']
    have h2 := Finset.le_sup (f := fun x : G × G => b x.1 x.2) hF
    have := tr x _ {y | r < dst φ x y ∧ dst φ x y ≤ (F ×ˢ F).sup fun x => b x.1 x.2}
      (fun y hy => by
        have e' : dst φ x (x * y) = dst φ 1 y := by rw [← dst_mul x 1]; simp
        exact ⟨by simpa [e'] using hy.1, by simpa [e'] using hy.2.trans h2⟩) _ _ h1
    simpa using this
  choose b hb using main
  refine ⟨fun r => (Finset.range (r + 1)).sup b, fun r r' h =>
    Finset.sup_mono (Finset.range_mono (by omega)), fun r x u u' h1 h2 h3 => ?_⟩
  refine (hb r x u u' h1 h2 h3).mono fun y hy => ⟨hy.1, hy.2.trans ?_⟩
  exact Finset.le_sup (f := b) (Finset.mem_range.2 (Nat.lt_succ_self r))

end Et0l.Edge
