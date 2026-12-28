-- A minimal counterexample has no 4-cycle.
import SubcubicPacking.Minimal
import SubcubicPacking.Install

namespace SubcubicPacking
open Classical
open Square.Graph (Corner side slot attach)
set_option linter.all false
variable {V : Type} {G : SimpleGraph V}

theorem two_others {D : Type} {H : SimpleGraph D} (s : Subcubic H) (x y : D) (h : H.Adj x y) :
    ∃ u v, ∀ t, H.Adj y t → t ≠ x → t = u ∨ t = v := by
  by_cases e : ∃ u, H.Adj y u ∧ u ≠ x
  · obtain ⟨u,yu,ux⟩ := e
    by_cases e : ∃ v, H.Adj y v ∧ v ≠ x ∧ v ≠ u
    · obtain ⟨v,yv,vx,vu⟩ := e
      refine ⟨u,v,fun t yt tx => ?_⟩
      exact (s h.symm yu yv yt ux.symm vx.symm vu.symm).resolve_left tx
    · push Not at e
      exact ⟨u,u,fun t yt tx => .inl (e t yt tx)⟩
  · push Not at e
    exact ⟨x,x,fun t yt tx => (tx (e t yt)).elim⟩

def sq {D : Type} (H : SimpleGraph D) (s : Subcubic H) : Square.Graph D where
  E := H.Adj
  sym := fun h => h.symm
  irr := fun h => h.ne rfl
  deg := two_others s

/-- The same unordered pair. -/
def Same {D : Type} (a b x z : D) : Prop := (a = x ∧ b = z) ∨ (a = z ∧ b = x)

/-- The two opposite pairs of spoke ends, joined. -/
def aug {D : Type} (H : SimpleGraph D) (x z y w : D) : SimpleGraph D where
  Adj a b := H.Adj a b ∨ (a ≠ b ∧ (Same a b x z ∨ Same a b y w))
  symm := ⟨fun a b h => h.elim (fun e => .inl e.symm) fun e => .inr ⟨e.1.symm, by
    have := e.2; unfold Same at *; tauto⟩⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) fun e => e.1 rfl⟩

/-- Drop the listed pairs. -/
def trim {D : Type} (H : SimpleGraph D) (p q : Prop) (x z y w : D) : SimpleGraph D where
  Adj a b := H.Adj a b ∧ ¬ (p ∧ Same a b x z) ∧ ¬ (q ∧ Same a b y w)
  symm := ⟨fun a b h => ⟨h.1.symm, by have := h.2; unfold Same at *; tauto⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- A 4-cycle with its four spokes. `ext` is the exterior. -/
structure Ring (G : SimpleGraph V) (q : Corner → V) (s : Corner → {x : V // ∀ i, x ≠ q i}) : Prop where
  rim : ∀ i j, G.Adj (q i) (q j) ↔ side i ≠ side j
  inj : ∀ i j, q i = q j → i = j
  spoke : ∀ i, G.Adj (q i) (s i).1
  only : ∀ i (t : {x : V // ∀ i, x ≠ q i}), G.Adj (q i) t.1 → t = s i
  clear : ∀ i a b, G.Adj (s i).1 a → G.Adj (s i).1 b → ¬ G.Adj a b
  apart : ∀ i j, side i ≠ side j → s i ≠ s j

namespace Ring
variable {q : Corner → V} {s : Corner → {x : V // ∀ i, x ≠ q i}}
abbrev Ext (q : Corner → V) := {x : V // ∀ i, x ≠ q i}
def ext (G : SimpleGraph V) (q : Corner → V) : SimpleGraph (Ext q) := G.comap Subtype.val
def full (G : SimpleGraph V) (q : Corner → V) (s : Corner → Ext q) : SimpleGraph (Ext q) :=
  aug (ext G q) (s .x) (s .z) (s .y) (s .w)

theorem ne {a b : Ext q} (h : a ≠ b) : a.1 ≠ b.1 := fun k => h (Subtype.ext k)

theorem ext_sub (g : Subcubic G) : Subcubic (ext G q) := by
  intro x a b c d ha hb hc hd ab ac bc
  simp only [Subtype.ext_iff]
  exact g ha hb hc hd (ne ab) (ne ac) (ne bc)

/-- At a spoke end, three exterior neighbors cannot occur. -/
theorem three (r : Ring G q s) (g : Subcubic G) (i : Corner) {a b c : Ext q}
    (ha : (ext G q).Adj (s i) a) (hb : (ext G q).Adj (s i) b) (hc : (ext G q).Adj (s i) c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  rcases g ha hb hc (r.spoke i).symm (ne ab) (ne ac) (ne bc) with h|h|h
  · exact a.2 i h.symm
  · exact b.2 i h.symm
  · exact c.2 i h.symm

theorem distinct (r : Ring G q s) : s .x ≠ s .y ∧ s .x ≠ s .w ∧ s .z ≠ s .y ∧ s .z ≠ s .w :=
  ⟨r.apart _ _ (by decide),r.apart _ _ (by decide),r.apart _ _ (by decide),r.apart _ _ (by decide)⟩

/-- A neighbor that is not original is the opposite spoke end. -/
theorem fresh (r : Ring G q s) {a b : Ext q} (h : (full G q s).Adj a b) :
    (ext G q).Adj a b ∨ ((∃ i, a = s i) ∧
      ∀ c, (full G q s).Adj a c → (ext G q).Adj a c ∨ c = b) := by
  obtain ⟨d1,d2,d3,d4⟩ := r.distinct
  rcases h with h|⟨n,h⟩
  · exact .inl h
  refine .inr ⟨?_,?_⟩
  · unfold Same at h
    rcases h with (⟨h,_⟩|⟨h,_⟩)|(⟨h,_⟩|⟨h,_⟩) <;> exact ⟨_,h⟩
  · rintro c (k|⟨m,k⟩)
    · exact .inl k
    · right
      unfold Same at h k
      grind

theorem full_sub (r : Ring G q s) (g : Subcubic G) : Subcubic (full G q s) := by
  intro x a b c d ha hb hc hd ab ac bc
  by_contra no
  push Not at no
  have key : ∀ {a b c d : Ext q}, (full G q s).Adj x a → (full G q s).Adj x b →
      (full G q s).Adj x c → (full G q s).Adj x d → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (ext G q).Adj x a := by
    intro a b c d ha hb hc hd ab ac ad bc bd cd
    rcases r.fresh ha with h|⟨⟨i,rfl⟩,h⟩
    · exact h
    · exact (r.three g i ((h _ hb).resolve_right ab.symm) ((h _ hc).resolve_right ac.symm)
        ((h _ hd).resolve_right ad.symm) bc bd cd).elim
  have ea := key ha hb hc hd ab ac (Ne.symm no.1) bc (Ne.symm no.2.1) (Ne.symm no.2.2)
  have eb := key hb ha hc hd ab.symm bc (Ne.symm no.2.1) ac (Ne.symm no.1) (Ne.symm no.2.2)
  have ec := key hc ha hb hd ac.symm bc.symm (Ne.symm no.2.2) ab (Ne.symm no.1) (Ne.symm no.2.1)
  have ed := key hd ha hb hc no.1 no.2.1 no.2.2 ab ac bc
  rcases ext_sub g ea eb ec ed ab ac bc with h|h|h
  · exact no.1 h
  · exact no.2.1 h
  · exact no.2.2 h

abbrev Comp (G : SimpleGraph V) (q : Corner → V) (s : Corner → Ext q) := (full G q s).ConnectedComponent
def Pet (K : Comp G q s) : Prop := Nonempty (K.toSimpleGraph ≃g petersen)
def comp (G : SimpleGraph V) (q : Corner → V) (s : Corner → Ext q) (a : Ext q) : Comp G q s :=
  (full G q s).connectedComponentMk a

theorem comp_adj {a b : Ext q} (h : (full G q s).Adj a b) : comp G q s a = comp G q s b :=
  SimpleGraph.ConnectedComponent.sound h.reachable

/-- In a Petersen component every vertex has three distinct neighbors. -/
theorem petNbrs [Fintype V] {K : Comp G q s} (p : Pet K) {a : Ext q} (h : comp G q s a = K) :
    ∃ b c d, (full G q s).Adj a b ∧ (full G q s).Adj a c ∧ (full G q s).Adj a d ∧
      b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨b,c,d,hb,hc,hd,bc,bd,cd⟩ := iso_cubic p ⟨a,h⟩
  exact ⟨b.1,c.1,d.1,hb,hc,hd,fun k => bc (Subtype.ext k),fun k => bd (Subtype.ext k),
    fun k => cd (Subtype.ext k)⟩

/-- In a Petersen component a spoke end has a new neighbor. -/
theorem petNew [Fintype V] (r : Ring G q s) (g : Subcubic G) {K : Comp G q s} (p : Pet K) {i : Corner}
    (h : comp G q s (s i) = K) :
    ∃ b, (full G q s).Adj (s i) b ∧ ¬ (ext G q).Adj (s i) b ∧
      (∀ c, (full G q s).Adj (s i) c → (ext G q).Adj (s i) c ∨ c = b) ∧
      ∃ c, (ext G q).Adj (s i) c := by
  obtain ⟨b,c,d,hb,hc,hd,bc,bd,cd⟩ := petNbrs p h
  have key : ∀ {b c d : Ext q}, (full G q s).Adj (s i) b → (full G q s).Adj (s i) c → b ≠ c →
      ¬ (ext G q).Adj (s i) b → _ := fun {b c d} hb hc bc nb =>
    show ∃ b, (full G q s).Adj (s i) b ∧ ¬ (ext G q).Adj (s i) b ∧
      (∀ c, (full G q s).Adj (s i) c → (ext G q).Adj (s i) c ∨ c = b) ∧
      ∃ c, (ext G q).Adj (s i) c from
      let k := ((r.fresh hb).resolve_left nb).2
      ⟨b,hb,nb,k,c,(k c hc).resolve_right bc.symm⟩
  by_cases nb : (ext G q).Adj (s i) b
  · by_cases nc : (ext G q).Adj (s i) c
    · by_cases nd : (ext G q).Adj (s i) d
      · exact (r.three g i nb nc nd bc bd cd).elim
      · exact key (d := d) hd hb bd.symm nd
    · exact key (d := d) hc hb bc.symm nc
  · exact key (d := d) hb hc bc nb

def opp : Corner → Corner | .x => .z | .z => .x | .y => .w | .w => .y

theorem opp_side (i : Corner) : side (opp i) = side i := by cases i <;> rfl

theorem petOpp [Fintype V] (r : Ring G q s) (g : Subcubic G) {K : Comp G q s} (p : Pet K) {i : Corner}
    (h : comp G q s (s i) = K) :
    s i ≠ s (opp i) ∧ (full G q s).Adj (s i) (s (opp i)) ∧ ¬ (ext G q).Adj (s i) (s (opp i)) ∧
      ∃ c, (ext G q).Adj (s i) c := by
  obtain ⟨b,hb,nb,_,c,hc⟩ := r.petNew g p h
  obtain ⟨d1,d2,d3,d4⟩ := r.distinct
  have : b = s (opp i) := by
    rcases hb with hb|⟨n,hb⟩
    · exact (nb hb).elim
    · unfold Same at hb
      cases i <;> simp only [opp] <;> grind
  subst this
  exact ⟨hb.ne,hb,nb,c,hc⟩

/-- A Petersen component meets a spoke end. -/
theorem petMeets [Fintype V] (r : Ring G q s) (g : Subcubic G) (h : G.Connected) {K : Comp G q s}
    (p : Pet K) : ∃ i, comp G q s (s i) = K := by
  by_contra no
  push Not at no
  obtain ⟨⟨a,ha⟩⟩ : Nonempty K.supp := by
    obtain ⟨e⟩ := p
    exact ⟨e.symm (pairs 0)⟩
  have := closed_all h (fun v => ∃ d : Ext q, d.1 = v ∧ comp G q s d = K) ⟨a.1,a,rfl,ha⟩ (by
    rintro x y ⟨d,rfl,hd⟩ e
    by_cases hy : ∃ i, y = q i
    · obtain ⟨i,rfl⟩ := hy
      exact (no i (r.only i d e.symm ▸ hd)).elim
    · push Not at hy
      refine ⟨⟨y,hy⟩,rfl,?_⟩
      rw [← hd]
      exact (comp_adj (.inl (show (ext G q).Adj d ⟨y,hy⟩ from e))).symm) (q .x)
  obtain ⟨d,hd,_⟩ := this
  exact d.2 _ hd

def cutX (G : SimpleGraph V) (q : Corner → V) (s : Corner → Ext q) : Prop := Pet (comp G q s (s .x))
def cutY (G : SimpleGraph V) (q : Corner → V) (s : Corner → Ext q) : Prop :=
  Pet (comp G q s (s .y)) ∧ ¬ (cutX G q s ∧ comp G q s (s .x) = comp G q s (s .y))
def used (G : SimpleGraph V) (q : Corner → V) (s : Corner → Ext q) : SimpleGraph (Ext q) :=
  trim (full G q s) (cutX G q s) (cutY G q s) (s .x) (s .z) (s .y) (s .w)

/-- What is asked of a coloring on one component. -/
structure Part (G : SimpleGraph V) (q : Corner → V) (s : Corner → Ext q) (K : Comp G q s)
    (c : Ext q → Fin 6) : Prop where
  edge : ∀ a b, comp G q s a = K → comp G q s b = K → (used G q s).Adj a b → c a ≠ c b
  walk : ∀ a b d, comp G q s a = K → comp G q s b = K → comp G q s d = K → a ≠ d →
    (used G q s).Adj a b → (used G q s).Adj b d → c a ≠ 0 → c a ≠ c d
  whiteX : cutX G q s → comp G q s (s .x) = K → ∀ t,
    (ext G q).Adj (s .x) t ∨ (ext G q).Adj (s .z) t → c t = 0
  whiteY : cutY G q s → comp G q s (s .y) = K → ∀ t,
    (ext G q).Adj (s .y) t ∨ (ext G q).Adj (s .w) t → c t = 0

noncomputable def spread (K : Comp G q s) (c : K.supp → Fin 6) (a : Ext q) : Fin 6 :=
  if h : a ∈ K.supp then c ⟨a,h⟩ else 0

theorem spread_eq (K : Comp G q s) (c : K.supp → Fin 6) {a : Ext q} (h : comp G q s a = K) :
    spread K c a = c ⟨a,h⟩ := dif_pos h

/-- The coloring of a Petersen component from the deleted edge at corner `i`. -/
theorem petColor [Fintype V] (r : Ring G q s) (g : Subcubic G) {K : Comp G q s} (p : Pet K) {i : Corner}
    (h : comp G q s (s i) = K) :
    ∃ c : Ext q → Fin 6,
      (∀ a b, comp G q s a = K → comp G q s b = K → (full G q s).Adj a b →
        ¬ Same a b (s i) (s (opp i)) → c a ≠ c b) ∧
      (∀ a b d, comp G q s a = K → comp G q s b = K → comp G q s d = K → a ≠ d →
        (full G q s).Adj a b → ¬ Same a b (s i) (s (opp i)) →
        (full G q s).Adj b d → ¬ Same b d (s i) (s (opp i)) → c a ≠ 0 → c a ≠ c d) ∧
      ∀ t, (ext G q).Adj (s i) t ∨ (ext G q).Adj (s (opp i)) t → c t = 0 := by
  obtain ⟨n,e,ne',_⟩ := r.petOpp g p h
  have h' : comp G q s (s (opp i)) = K := (comp_adj e).symm.trans h
  let u : K.supp := ⟨s i,h⟩
  let v : K.supp := ⟨s (opp i),h'⟩
  obtain ⟨c,⟨g1,g2⟩,g3⟩ := cutColor2 p (a := u) (b := v) e
  have cutAdj : ∀ a b (ha : comp G q s a = K) (hb : comp G q s b = K), (full G q s).Adj a b →
      ¬ Same a b (s i) (s (opp i)) → (cutEdge K.toSimpleGraph u v).Adj ⟨a,ha⟩ ⟨b,hb⟩ := by
    intro a b ha hb e n
    refine ⟨e,fun k => n ?_⟩
    simpa [Subtype.ext_iff,Same,u,v] using k
  refine ⟨spread K c,?_,?_,?_⟩
  · intro a b ha hb e n
    rw [spread_eq K c ha,spread_eq K c hb]
    exact g1 _ _ (cutAdj a b ha hb e n)
  · intro a b d ha hb hd ad e n e' n'
    rw [spread_eq K c ha,spread_eq K c hd]
    exact g2 _ ⟨b,hb⟩ _ (fun k => ad (congrArg Subtype.val k)) (cutAdj a b ha hb e n) (cutAdj b d hb hd e' n')
  · intro t ht
    have ht' : comp G q s t = K := by
      rcases ht with k|k
      · exact (comp_adj (.inl k)).symm.trans h
      · exact (comp_adj (.inl k)).symm.trans h'
    rw [spread_eq K c ht']
    apply g3
    rcases ht with k|k
    · left
      refine cutAdj _ _ h ht' (.inl k) ?_
      rintro (⟨_,rfl⟩|⟨k',_⟩)
      · exact ne' k
      · exact n k'
    · right
      refine cutAdj _ _ h' ht' (.inl k) ?_
      rintro (⟨k',_⟩|⟨_,rfl⟩)
      · exact n k'.symm
      · exact ne' k.symm

theorem part [Fintype V] (r : Ring G q s) (g : Subcubic G) (h : G.Connected)
    (small : Below (Fintype.card V)) (K : Comp G q s) : ∃ c, Part G q s K c := by
  have lt : Fintype.card K.supp < Fintype.card V := by
    have a : Fintype.card K.supp ≤ Fintype.card (Ext q) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have b : Fintype.card (Ext q) < Fintype.card V :=
      Fintype.card_subtype_lt (x := q .x) (fun k => k .x rfl)
    omega
  by_cases p : Pet K
  · by_cases hx : comp G q s (s .x) = K
    · have cx : cutX G q s := by unfold cutX; rw [hx]; exact p
      obtain ⟨c,c1,c2,c3⟩ := r.petColor g p hx
      refine ⟨c,fun a b ha hb e => c1 a b ha hb e.1 fun k => e.2.1 ⟨cx,k⟩,
        fun a b d ha hb hd ad e e' => c2 a b d ha hb hd ad e.1 (fun k => e.2.1 ⟨cx,k⟩) e'.1
          (fun k => e'.2.1 ⟨cx,k⟩),fun _ _ t ht => c3 t ht,?_⟩
      exact fun cy hy => (cy.2 ⟨cx,hx.trans hy.symm⟩).elim
    · have hy : comp G q s (s .y) = K := by
        obtain ⟨i,hi⟩ := r.petMeets g h p
        obtain ⟨_,e,_⟩ := r.petOpp g p hi
        cases i with
        | x => exact (hx hi).elim
        | z => exact (hx ((comp_adj e).symm.trans hi)).elim
        | y => exact hi
        | w => exact (comp_adj e).symm.trans hi
      have cy : cutY G q s := ⟨by rw [hy]; exact p,fun k => hx (k.2.trans hy)⟩
      obtain ⟨c,c1,c2,c3⟩ := r.petColor g p hy
      exact ⟨c,fun a b ha hb e => c1 a b ha hb e.1 fun k => e.2.2 ⟨cy,k⟩,
        fun a b d ha hb hd ad e e' => c2 a b d ha hb hd ad e.1 (fun k => e.2.2 ⟨cy,k⟩) e'.1
          (fun k => e'.2.2 ⟨cy,k⟩),fun _ k => (hx k).elim,fun _ _ t ht => c3 t ht⟩
  · have hs : Subcubic K.toSimpleGraph := by
      intro x a b c d ha hb hc hd ab ac bc
      have := r.full_sub g ha hb hc hd (fun k => ab (Subtype.ext k)) (fun k => ac (Subtype.ext k))
        (fun k => bc (Subtype.ext k))
      exact this.imp (fun k => Subtype.ext k) (Or.imp (fun k => Subtype.ext k) (fun k => Subtype.ext k))
    obtain ⟨c,g1,g2⟩ := small K.supp K.toSimpleGraph lt K.connected_toSimpleGraph hs p
    refine ⟨spread K c,?_,?_,?_,?_⟩
    · intro a b ha hb e
      rw [spread_eq K c ha,spread_eq K c hb]
      exact g1 _ _ e.1
    · intro a b d ha hb hd ad e e'
      rw [spread_eq K c ha,spread_eq K c hd]
      exact g2 _ ⟨b,hb⟩ _ (fun k => ad (congrArg Subtype.val k)) e.1 e'.1
    · intro cx hx
      unfold cutX at cx
      rw [hx] at cx
      exact (p cx).elim
    · intro cy hy
      have := cy.1
      rw [hy] at this
      exact (p this).elim

theorem exterior [Fintype V] (r : Ring G q s) (g : Subcubic G) (h : G.Connected)
    (small : Below (Fintype.card V)) :
    ∃ c, Good (used G q s) c ∧
      (cutX G q s → ∀ t, (ext G q).Adj (s .x) t ∨ (ext G q).Adj (s .z) t → c t = 0) ∧
      (cutY G q s → ∀ t, (ext G q).Adj (s .y) t ∨ (ext G q).Adj (s .w) t → c t = 0) := by
  choose f hf using r.part g h small
  have look : ∀ {a K}, comp G q s a = K → f (comp G q s a) a = f K a := fun h => by rw [h]
  refine ⟨fun a => f (comp G q s a) a,⟨?_,?_⟩,?_,?_⟩
  · intro a b e
    have k := comp_adj e.1
    beta_reduce
    rw [look k]
    exact (hf _).edge a b k rfl e
  · intro a b d ad e e'
    have k := comp_adj e.1
    have k' := comp_adj e'.1
    beta_reduce
    rw [look (k.trans k')]
    exact (hf _).walk a b d (k.trans k') k' rfl ad e e'
  · intro cx t ht
    have : comp G q s (s .x) = comp G q s t := by
      rcases ht with k|k
      · exact comp_adj (.inl k)
      · obtain ⟨_,e,_⟩ := r.petOpp g cx rfl
        exact (comp_adj e).trans (comp_adj (.inl k))
    exact (hf _).whiteX cx this t ht
  · intro cy t ht
    have : comp G q s (s .y) = comp G q s t := by
      rcases ht with k|k
      · exact comp_adj (.inl k)
      · obtain ⟨_,e,_⟩ := r.petOpp g cy.1 rfl
        exact (comp_adj e).trans (comp_adj (.inl k))
    exact (hf _).whiteY cy this t ht

theorem encode_zero : Square.Graph.Omitted.encode 0 = 0 := by
  simp [Square.same,Square.Graph.Omitted.encode,Square.nil_a,Square.nil_b,Square.nil_c,Square.nil_d,Square.nil_e]

theorem used_sub (r : Ring G q s) (g : Subcubic G) : Subcubic (used G q s) :=
  fun ha hb hc hd => r.full_sub g ha.1 hb.1 hc.1 hd.1

theorem masks {D : Type} {H : SimpleGraph D} (g : Subcubic H) {c : D → Fin 6} (h : Good H c) :
    (sq H g).Good (fun a => Square.Graph.Omitted.encode (c a).val) := by
  have le : ∀ a, (c a).val ≤ 5 := fun a => by omega
  refine ⟨fun a => Square.Graph.Omitted.atom _ (le a),?_,?_⟩
  · exact fun e k => h.1 _ _ e (Fin.ext (Square.Graph.Omitted.inj _ _ (le _) (le _) k))
  · rintro a b n (e|⟨m,e,k⟩)
    · exact Square.Graph.Omitted.clean _ _ fun _ k => h.1 _ _ e (Fin.ext k)
    · exact Square.Graph.Omitted.clean _ _ fun z k' => h.2 _ _ _ n e k (fun z' => z (by simp [z'])) (Fin.ext k')

theorem spot (r : Ring G q s) (g : Subcubic G) (i : Corner) : (sq (ext G q) (ext_sub g)).Spot (s i) := by
  constructor
  · by_contra no
    push Not at no
    obtain ⟨a,ha,_,_⟩ := no (s i) (s i)
    obtain ⟨b,hb,ba,_⟩ := no a a
    obtain ⟨c,hc,ca,cb⟩ := no a b
    exact r.three g i ha hb hc ba.symm ca.symm cb.symm
  · exact fun ha hb => r.clear i _ _ ha hb

theorem thin (r : Ring G q s) (g : Subcubic G) {i j : Corner} (ij : i ≠ j) (e : s i = s j) :
    (sq (ext G q) (ext_sub g)).Thin (s i) := by
  intro a b ha hb
  by_contra ab
  rcases g ha hb (r.spoke i).symm (e ▸ (r.spoke j).symm) (ne ab) (a.2 i) (b.2 i) with h|h|h
  · exact a.2 _ h.symm
  · exact b.2 _ h.symm
  · exact ij (r.inj _ _ h.symm)

theorem joined [Fintype V] (r : Ring G q s) (g : Subcubic G) {c : Ext q → Fin 6} (i : Corner) (p : Prop)
    (pet : p → Pet (comp G q s (s i)))
    (hp : ∀ a b, (used G q s).Adj a b → (full G q s).Adj a b)
    (keep : ¬ p → s i ≠ s (opp i) → (used G q s).Adj (s i) (s (opp i)))
    (wh : p → ∀ t, (ext G q).Adj (s i) t ∨ (ext G q).Adj (s (opp i)) t → c t = 0) :
    (sq (ext G q) (ext_sub g)).Joined (sq (used G q s) (r.used_sub g))
      (fun a => Square.Graph.Omitted.encode (c a).val) (s i) (s (opp i)) := by
  intro n
  obtain ⟨d1,d2,d3,d4⟩ := r.distinct
  have side1 : ∀ i, s i ≠ s (opp i) → ∀ t, (used G q s).Adj (s i) t → (ext G q).Adj (s i) t ∨ t = s (opp i) := by
    intro i n t e
    rcases hp _ _ e with h|⟨_,h⟩
    · exact .inl h
    · right
      unfold Same at h
      cases i <;> simp only [opp] at * <;> grind
  have oo : opp (opp i) = i := by cases i <;> rfl
  refine ⟨side1 i n,?_,?_⟩
  · have := side1 (opp i) (by rw [oo]; exact n.symm)
    rwa [oo] at this
  · by_cases hp' : p
    · right
      have P := pet hp'
      obtain ⟨_,e,_,c1,h1⟩ := r.petOpp g P rfl
      obtain ⟨_,_,_,c2,h2⟩ := r.petOpp g (i := opp i) P (comp_adj e).symm
      exact ⟨⟨c1,h1⟩,⟨c2,h2⟩,fun t ht => by simp only [wh hp' t (.inl ht)]; exact encode_zero,
        fun t ht => by simp only [wh hp' t (.inr ht)]; exact encode_zero⟩
    · exact .inl (keep hp' n)

theorem packable [Fintype V] (r : Ring G q s) (g : Subcubic G) (h : G.Connected)
    (small : Below (Fintype.card V)) : Packable G := by
  obtain ⟨c,gc,wx,wy⟩ := r.exterior g h small
  obtain ⟨d1,d2,d3,d4⟩ := r.distinct
  have geo : (sq (ext G q) (ext_sub g)).Geometry (s .x) (s .z) (s .y) (s .w) :=
    ⟨r.spot g _,r.spot g _,r.spot g _,r.spot g _,d1,d2,d3,d4,
      r.thin g (by decide),r.thin g (by decide)⟩
  have sub : ∀ a b, (ext G q).Adj a b → (full G q s).Adj a b := fun _ _ => .inl
  have inn : ∀ {a b}, (ext G q).Adj a b → (used G q s).Adj a b := by
    intro a b e
    refine ⟨.inl e,?_,?_⟩
    · rintro ⟨p,k⟩
      obtain ⟨_,_,n,_⟩ := r.petOpp g p rfl
      rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact n e
      · exact n e.symm
    · rintro ⟨p,k⟩
      obtain ⟨_,_,n,_⟩ := r.petOpp g p.1 rfl
      rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact n e
      · exact n e.symm
  have jx := r.joined g (c := c) .x (cutX G q s) id (fun _ _ e => e.1) (by
    intro p n
    refine ⟨.inr ⟨n,.inl (.inl ⟨rfl,rfl⟩)⟩,fun k => p k.1,?_⟩
    rintro ⟨_,⟨k,_⟩|⟨k,_⟩⟩
    · exact d1 k
    · exact d2 k) wx
  have jy := r.joined g (c := c) .y (cutY G q s) (·.1) (fun _ _ e => e.1) (by
    intro p n
    refine ⟨.inr ⟨n,.inr (.inl ⟨rfl,rfl⟩)⟩,?_,fun k => p k.1⟩
    rintro ⟨_,⟨k,_⟩|⟨k,_⟩⟩
    · exact d1 k.symm
    · exact d3 k.symm) wy
  obtain ⟨f,f1,f2⟩ := Square.Graph.squareExtension geo (F := sq (used G q s) (r.used_sub g)) inn jx jy
    (masks _ gc)
  let place : V → Ext q ⊕ Corner := fun v =>
    if h : ∃ i, v = q i then .inr h.choose else .inl ⟨v,by push Not at h; exact h⟩
  have pq : ∀ i, place (q i) = .inr i := by
    intro i
    have e : ∃ j, q i = q j := ⟨i,rfl⟩
    simp only [place,dif_pos e]
    exact congrArg _ (r.inj _ _ e.choose_spec).symm
  have pd : ∀ d : Ext q, place d.1 = .inl d := by
    intro d
    have e : ¬ ∃ j, d.1 = q j := by push Not; exact d.2
    simp only [place,dif_neg e]
  have cases' : ∀ v, (∃ i, v = q i) ∨ ∃ d : Ext q, v = d.1 := by
    intro v
    by_cases h : ∃ i, v = q i
    · exact .inl h
    · exact .inr ⟨⟨v,by push Not at h; exact h⟩,rfl⟩
  have sl : ∀ i, slot (s .x) (s .z) (s .y) (s .w) i = s i := by intro i; cases i <;> rfl
  have adj : ∀ a b, G.Adj a b → (sq (ext G q) (ext_sub g)).attach
      (slot (s .x) (s .z) (s .y) (s .w)) (place a) (place b) := by
    intro a b e
    rcases cases' a with ⟨i,rfl⟩|⟨a,rfl⟩ <;> rcases cases' b with ⟨j,rfl⟩|⟨b,rfl⟩
    · rw [pq,pq]; exact (r.rim i j).mp e
    · rw [pq,pd]; exact (r.only i b e).trans (sl i).symm
    · rw [pq,pd]; exact (r.only j a e.symm).trans (sl j).symm
    · rw [pd,pd]; exact e
  have inj : ∀ a b, place a = place b → a = b := by
    intro a b e
    rcases cases' a with ⟨i,rfl⟩|⟨a,rfl⟩ <;> rcases cases' b with ⟨j,rfl⟩|⟨b,rfl⟩
    · rw [pq,pq] at e; exact congrArg q (Sum.inr.inj e)
    · rw [pq,pd] at e; exact absurd e (by simp)
    · rw [pq,pd] at e; exact absurd e (by simp)
    · rw [pd,pd] at e; exact congrArg _ (Sum.inl.inj e)
  exact ⟨fun v => f (place v),fun a b e => f1 _ _ (adj a b e),
    fun a b d n e e' z k => z (f2 _ _ _ (fun k => n (inj _ _ k)) (adj a b e) (adj b d e') k)⟩

end Ring

variable [Fintype V]

theorem Least.noTri (h : Least G) {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) :
    (∀ y z, G.Adj a y → G.Adj a z → ¬ G.Adj y z) ∧
    ∀ x, G.Adj a x → ∀ y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z := by
  have s : TriangleRestriction.SquareAt (tr G h.sub) a := ⟨b,c,d,ab,bc,cd,da,ac,bd⟩
  constructor
  · exact fun y z ay az yz => (h.triangles.squareFree ⟨y,z,ay,yz,az.symm⟩).1 s
  · exact fun x ax y z xy xz yz => (h.triangles.squareFree ⟨y,z,xy,yz,xz.symm⟩).2 a ax.symm s

theorem Least.spoke (h : Least G) {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) :
    ∃ u, G.Adj a u ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧
      ∀ t, G.Adj a t → t ≠ b → t ≠ d → t = u := by
  obtain ⟨x,y,z,n⟩ := h.nbrs a
  have nt := (h.noTri ab bc cd da ac bd).1
  obtain ⟨u,au,ub,ud⟩ : ∃ u, G.Adj a u ∧ u ≠ b ∧ u ≠ d := by
    by_contra no
    push Not at no
    have h1 := no x n.xa; have h2 := no y n.xb; have h3 := no z n.xc
    have n1 := n.ab; have n2 := n.ac; have n3 := n.bc
    clear nt no n h ab bc cd da
    by_cases x = b <;> by_cases y = b <;> by_cases z = b <;> simp_all
  refine ⟨u,au,au.ne.symm,ub,?_,ud,?_⟩
  · rintro rfl
    exact nt u b au ab bc.symm
  · intro t at' tb td
    rcases h.sub ab da.symm au at' bd ub.symm ud.symm with k|k|k
    · exact (tb k).elim
    · exact (td k).elim
    · exact k

theorem Least.noSquare (h : Least G) {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) : False := by
  let q : Corner → V := slot a c b d
  obtain ⟨ua,a1,a2,a3,a4,a5,a6⟩ := h.spoke ab bc cd da ac bd
  obtain ⟨ub,b1,b2,b3,b4,b5,b6⟩ := h.spoke bc cd da ab bd ac.symm
  obtain ⟨uc,c1,c2,c3,c4,c5,c6⟩ := h.spoke cd da ab bc ac.symm bd.symm
  obtain ⟨ud,d1,d2,d3,d4,d5,d6⟩ := h.spoke da ab bc cd bd.symm ac
  have out : ∀ {x}, x ≠ a → x ≠ b → x ≠ c → x ≠ d → ∀ i, x ≠ q i := by
    intro x ha hb hc hd i
    cases i <;> assumption
  let s : Corner → Ring.Ext q := slot ⟨ua,out a2 a3 a4 a5⟩ ⟨uc,out c4 c5 c2 c3⟩
    ⟨ub,out b5 b2 b3 b4⟩ ⟨ud,out d3 d4 d5 d2⟩
  have ta := h.noTri ab bc cd da ac bd
  have tb := h.noTri bc cd da ab bd ac.symm
  have tc := h.noTri cd da ab bc ac.symm bd.symm
  have td := h.noTri da ab bc cd bd.symm ac
  have nac : ¬ G.Adj a c := fun e => ta.1 b c ab e bc
  have nbd : ¬ G.Adj b d := fun e => tb.1 c d bc e cd
  have r : Ring G q s := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i j
      cases i <;> cases j <;> simp only [q,slot,side,ne_eq,not_true_eq_false,iff_false,iff_true,
        SimpleGraph.irrefl,not_false_eq_true,reduceCtorEq] <;>
        first | assumption | exact G.symm.symm _ _ (by assumption) | (intro e; first | exact nac e | exact nac e.symm | exact nbd e | exact nbd e.symm)
    · have := ab.ne; have := bc.ne; have := cd.ne; have := da.ne
      intro i j
      cases i <;> cases j <;> simp only [q,slot] <;> grind
    · intro i; cases i <;> assumption
    · intro i t e
      apply Subtype.ext
      have t1 := t.2 .x; have t2 := t.2 .z; have t3 := t.2 .y; have t4 := t.2 .w
      cases i
      · exact a6 _ e t3 t4
      · exact c6 _ e t4 t3
      · exact b6 _ e t2 t1
      · exact d6 _ e t1 t2
    · intro i
      cases i
      · exact ta.2 _ a1
      · exact tc.2 _ c1
      · exact tb.2 _ b1
      · exact td.2 _ d1
    · intro i j ij e
      have e' := congrArg Subtype.val e
      cases i <;> cases j <;> simp only [side,ne_eq,not_true_eq_false,reduceCtorEq,not_false_eq_true] at ij <;>
        simp only [s,slot] at e'
      · exact ta.1 b ua ab a1 (e' ▸ b1)
      · exact ta.1 d ua da.symm a1 (e' ▸ d1)
      · exact tc.1 b uc bc.symm c1 (e' ▸ b1)
      · exact tc.1 d uc cd c1 (e' ▸ d1)
      · exact tb.1 a ub ab.symm b1 (e' ▸ a1)
      · exact tb.1 c ub bc b1 (e' ▸ c1)
      · exact td.1 a ud da d1 (e' ▸ a1)
      · exact td.1 c ud cd.symm d1 (e' ▸ c1)
  exact h.bad (r.packable h.sub h.conn h.small)

namespace Least

/-- Two vertices share at most one neighbor. -/
theorem square (h : Least G) (x y a b : V) (n : x ≠ y) (xa : G.Adj x a) (xb : G.Adj x b)
    (ya : G.Adj y a) (yb : G.Adj y b) : a = b := by
  by_contra ab
  exact h.noSquare xa ya.symm yb xb.symm n ab

end Least

end SubcubicPacking
