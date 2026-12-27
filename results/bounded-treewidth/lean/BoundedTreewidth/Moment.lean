import BoundedTreewidth.Small
import BoundedTreewidth.Statements

/-!
# The second moment of the number of orbits

Take a decorated block with two distinct vertices `a` and `b`, replace the colour at `a` by a
rooted graph with a further marked vertex `u`, and forget everything except the graph and its
vertices `b` and `u`. The block, `a` and the marked graph can be recovered.
-/

namespace BTW

open scoped ENNReal
open Filter Topology

variable {𝒢 : GClass}

/-! ### Recovering the block next to `b` on the way to `u` -/

/-- Vertices of the block that contains `b` and is nearest to `u`. -/
def Core2 {V : Type} (G : SimpleGraph V) (u b x : V) : Prop :=
  x = b ∨ (Avoid G b x u ∧ ∀ w, w ≠ x → w ≠ b → Avoid G w x b)

theorem Core2.map_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {u b x : V} (h : Core2 G u b x) : Core2 H (φ u) (φ b) (φ x) := by
  have hm : ∀ {w x y : V}, Avoid G w x y → Avoid H (φ w) (φ x) (φ y) := fun h =>
    Avoid.map φ φ.injective (fun _ _ h => φ.map_adj_iff.2 h) h
  rcases h with rfl | ⟨h1, h2⟩
  · exact .inl rfl
  · refine .inr ⟨hm h1, fun w hw hwb => ?_⟩
    have := hm (h2 (φ.symm w) (fun h => hw (by rw [← h]; simp)) (fun h => hwb (by rw [← h]; simp)))
    simpa using this

theorem Avoid.trans {V : Type} {G : SimpleGraph V} {w x y z : V} (h : Avoid G w x y)
    (h' : Avoid G w y z) : Avoid G w x z := Relation.ReflTransGen.trans h h'

theorem rtg_of_connected {V : Type} {G : SimpleGraph V} (h : G.Connected) (x y : V) :
    Relation.ReflTransGen G.Adj x y := by
  obtain ⟨p⟩ := h.preconnected x y
  induction p with
  | nil => exact .refl
  | cons h _ ih => exact .head h ih

section
variable {A : Type} {J : SimpleGraph A} {s : A → ℕ} {c : ∀ a, SimpleGraph (Fin (s a + 1))}

theorem core2_attach (hJ : IsBlock J) (hc : ∀ a, (c a).Connected) {a b : A} (hab : a ≠ b)
    (i : Fin (s a + 1)) (x : Σ a, Fin (s a + 1)) :
    Core2 (attach J s c) ⟨a, i⟩ (rt s b) x ↔ x.2 = 0 := by
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · by_contra h0
      by_cases hxb : x.1 = b
      · rw [← hxb] at h1
        exact hab ((fiber_closed h0 _ h1).1.trans hxb)
      · have h3 := h2 (rt s x.1) (fun h => h0 (by rw [← h]; rfl))
          (fun h => hxb (rt_injective h))
        exact (fiber_closed h0 _ h3).2 rfl
  · intro h0
    obtain ⟨v, rfl⟩ : ∃ v, rt s v = x := ⟨_, rt_eta h0⟩
    by_cases hvb : v = b
    · exact .inl (by rw [hvb])
    refine .inr ⟨?_, fun w hw hwb => ?_⟩
    · have h1 : Avoid (attach J s c) (rt s b) (rt s v) (rt s a) :=
        Avoid.map (rt s) rt_injective (fun _ _ h => attach_rt.2 h) (hJ.avoid hvb hab)
      have hne : ∀ j, (⟨a, j⟩ : Σ a, Fin (s a + 1)) ≠ rt s b := fun j h =>
        hab (congrArg Sigma.fst h)
      have h2 : Avoid (attach J s c) (rt s b) (rt s a) ⟨a, i⟩ :=
        rtg_lift (fun j => (⟨a, j⟩ : Σ a, Fin (s a + 1)))
          (fun _ _ h => ⟨attach_fiber.2 h, hne _, hne _⟩) (rtg_of_connected (hc a) 0 i)
      exact h1.trans h2
    · by_cases hw0 : w.2 = 0
      · obtain ⟨w', rfl⟩ : ∃ v, rt s v = w := ⟨_, rt_eta hw0⟩
        exact Avoid.map (rt s) rt_injective (fun _ _ h => attach_rt.2 h)
          (hJ.avoid (fun h => hw (by rw [h])) (fun h => hwb (by rw [h])))
      · have hne : ∀ a, rt s a ≠ w := fun a h => hw0 (by rw [← h]; rfl)
        exact rtg_lift (rt s) (fun _ _ h => ⟨attach_rt.2 h, hne _, hne _⟩)
          (rtg_of_connected hJ.2.1 v b)

theorem attach_connected (hJ : J.Connected) (hc : ∀ a, (c a).Connected) :
    (attach J s c).Connected := by
  have hr : ∀ {x y}, Relation.ReflTransGen (attach J s c).Adj x y →
      (attach J s c).Reachable x y := by
    intro x y h
    induction h with
    | refl => exact .refl _
    | tail _ h ih => exact ih.trans h.reachable
  have h1 : ∀ x : Σ a, Fin (s a + 1), (attach J s c).Reachable (rt s x.1) x := fun ⟨a, i⟩ =>
    hr (rtg_lift (fun j => (⟨a, j⟩ : Σ a, Fin (s a + 1))) (fun _ _ h => attach_fiber.2 h)
      (rtg_of_connected (hc a) 0 i))
  have h2 : ∀ a b, (attach J s c).Reachable (rt s a) (rt s b) := fun a b =>
    hr (rtg_lift (rt s) (fun _ _ h => attach_rt.2 h) (rtg_of_connected hJ a b))
  have : Nonempty A := hJ.nonempty
  exact { preconnected := fun x y => (h1 x).symm.trans ((h2 _ _).trans (h1 y))
          nonempty := ⟨rt s this.some⟩ }

end

/-! ### Rooted graphs with a marked vertex -/

/-- A rooted connected graph of the class with a further marked vertex. -/
structure MRG (𝒢 : GClass) extends RG 𝒢 where
  u : Fin (n + 1)

instance MRG.setoid : Setoid (MRG 𝒢) where
  r x y := ∃ φ : x.G ≃g y.G, φ 0 = 0 ∧ φ x.u = y.u
  iseqv :=
    { refl := fun _ => ⟨SimpleGraph.Iso.refl, rfl, rfl⟩
      symm := fun ⟨φ, h, h'⟩ => ⟨φ.symm, by rw [← h]; exact φ.symm_apply_apply 0,
        by rw [← h']; exact φ.symm_apply_apply _⟩
      trans := fun ⟨φ, h, k⟩ ⟨ψ, h', k'⟩ => ⟨φ.trans ψ, by
        change ψ (φ 0) = 0; rw [h, h'], by change ψ (φ _) = _; rw [k, k']⟩ }

def MCol (𝒢 : GClass) : Type := Quotient (MRG.setoid (𝒢 := 𝒢))

def MCol.size : MCol 𝒢 → ℕ :=
  Quotient.lift (fun x => x.n + 1) (by
    rintro x y ⟨φ, -⟩
    simpa using Fintype.card_congr φ.toEquiv)

theorem MCol.size_out (c : MCol 𝒢) : (Quotient.out c).n + 1 = c.size := by
  conv_rhs => rw [← Quotient.out_eq c]
  rfl

/-- Any connected graph of the class with vertices `b` and `u` has a copy rooted at `b` with
marked vertex `u`. -/
theorem exists_mrg {V : Type} [Finite V] {G : SimpleGraph V} (hG : 𝒢.mem G) (hc : G.Connected)
    (b u : V) : ∃ y : MRG 𝒢, y.n + 1 = Nat.card V ∧ ∃ Φ : G ≃g y.G, Φ b = 0 ∧ Φ u = y.u := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.card V = n + 1 :=
    ⟨Nat.card V - 1, by have : Nonempty V := ⟨b⟩; have := Nat.card_pos (α := V); omega⟩
  let e₀ : V ≃ Fin (n + 1) := Finite.equivFinOfCardEq hn
  let e : V ≃ Fin (n + 1) := e₀.trans (Equiv.swap (e₀ b) 0)
  have heb : e b = 0 := by simp [e]
  let G' : SimpleGraph (Fin (n + 1)) := G.comap e.symm
  let Φ : G ≃g G' := (SimpleGraph.Iso.comap e.symm G).symm
  have hΦ : ∀ v, Φ v = e v := fun v => rfl
  exact ⟨⟨⟨n, G', Φ.connected_iff.1 hc, 𝒢.of_embed e.symm.toEmbedding (fun _ _ h => h) hG⟩, e u⟩,
    hn.symm, Φ, heb, rfl⟩

/-! ### Blocks with two marked vertices -/

theorem Piece.Iso.real {U U' τ C : Type} {p : Piece C U τ} {p' : Piece C U' τ}
    (i : Piece.Iso p p') (h : p.Real 𝒢) : p'.Real 𝒢 := by
  obtain ⟨V, hV, K, f, hK, hb, h1, h2, h3⟩ := h
  refine ⟨V, hV, K, ((i.symm.e.sumCongr (Equiv.refl _)).toEmbedding).trans f, hK, hb, ?_, ?_, ?_⟩
  · intro u v
    exact (i.symm.adj u v).trans (h1 _ _)
  · intro u x
    exact (i.symm.att u x).trans (h2 _ _)
  · intro u w hw
    obtain ⟨y, hy⟩ := h3 _ _ hw
    exact ⟨(i.e.sumCongr (Equiv.refl _)) y, by
      rw [← hy]
      change f ((i.symm.e.sumCongr (Equiv.refl τ)) ((i.e.sumCongr (Equiv.refl τ)) y)) = f y
      congr 1
      rcases y with y | y
      · change Sum.inl (i.e.symm (i.e y)) = _; simp
      · rfl⟩

theorem Blk.out_real {k : ℕ} (c : Blk 𝒢 k) : (Quotient.out c.1).Real 𝒢 := by
  obtain ⟨p, hp, hr⟩ := c.2
  have : (Quotient.mk _ p : PCl 𝒢 k 0) = Quotient.mk _ (Quotient.out c.1) :=
    hp.trans (Quotient.out_eq _).symm
  exact (Quotient.exact this).some.real hr

/-- Without terminals, a piece of a block is the block itself. -/
theorem Piece.Real.block {C U : Type} [Nonempty U] {p : Piece C U (Fin 0)} (h : p.Real 𝒢) :
    IsBlock p.G := by
  obtain ⟨V, _, K, f, -, hb, h1, -, h3⟩ := h
  let g : U → V := fun u => f (.inl u)
  have hg : Function.Injective g := fun a b h => Sum.inl_injective (f.injective h)
  have hs : Function.Surjective g := by
    intro v
    obtain ⟨u⟩ := ‹Nonempty U›
    have := rtg_of_connected hb.2.1 (g u) v
    induction this with
    | refl => exact ⟨u, rfl⟩
    | tail _ h ih =>
      obtain ⟨u', rfl⟩ := ih
      obtain ⟨y | y, hy⟩ := h3 u' _ h
      · exact ⟨y, hy⟩
      · exact y.elim0
  let φ : p.G ≃g K := ⟨Equiv.ofBijective g ⟨hg, hs⟩, fun {a b} => (h1 a b).symm⟩
  refine ⟨(Equiv.ofBijective g ⟨hg, hs⟩).nontrivial_congr.2 hb.1, φ.connected_iff.2 hb.2.1, ?_⟩
  intro w a b
  have := hb.2.2 (g w) ⟨g a, fun h => a.2 (hg h)⟩ ⟨g b, fun h => b.2 (hg h)⟩
  let ψ : K.induce {g w}ᶜ →g p.G.induce {w}ᶜ :=
    ⟨fun v => ⟨φ.symm v.1, fun h => v.2 (by
      have h1 : φ.symm v.1 = w := h
      have h2 : v.1 = g w := (φ.apply_symm_apply v.1).symm.trans (congrArg φ h1)
      exact h2)⟩, fun {x y} h => by
        change p.G.Adj (φ.symm x.1) (φ.symm y.1)
        exact φ.symm.map_adj_iff.2 h⟩
  have h2 := this.map ψ
  have h4 : ∀ (x : ({w}ᶜ : Set U)) (hx), ψ ⟨g x, hx⟩ = x := fun x hx =>
    Subtype.ext (φ.symm_apply_apply x.1)
  rwa [h4, h4] at h2

/-- Orbits of the automorphism group of a piece. -/
abbrev Orb {C U τ : Type} (p : Piece C U τ) : Type :=
  Quot fun u v : U => ∃ i : Piece.Iso p p, i.e u = v

theorem Orb.exact {C U τ : Type} {p : Piece C U τ} {u v : U}
    (h : (Quot.mk _ u : Orb p) = Quot.mk _ v) : ∃ i : Piece.Iso p p, i.e u = v := by
  have h1 := Quot.eqvGen_exact h
  clear h
  induction h1 with
  | rel _ _ h => exact h
  | refl _ => exact ⟨.refl p, rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i.symm, by rw [← hi]; exact i.e.symm_apply_apply _⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    obtain ⟨i, hi⟩ := ih1
    obtain ⟨j, hj⟩ := ih2
    exact ⟨i.trans j, by change j.e (i.e _) = _; rw [hi, hj]⟩

/-! ### Replacing a colour -/

/-- The rooted graphs at the vertices of `p`, with the marked graph `m` in place of the one at
`a`. Marks outside `a` have no meaning. -/
noncomputable def alt {k : ℕ} (p : Piece (Col 𝒢) (Fin k) (Fin 0)) (a : Fin k) (m : MCol 𝒢)
    (v : Fin k) : MRG 𝒢 :=
  if v = a then m.out else ⟨(p.col v).out, 0⟩

theorem alt_same {k : ℕ} (p : Piece (Col 𝒢) (Fin k) (Fin 0)) (a : Fin k) (m : MCol 𝒢) :
    alt p a m a = m.out := ite_eq_left rfl

theorem alt_ne {k : ℕ} (p : Piece (Col 𝒢) (Fin k) (Fin 0)) {a v : Fin k} (m : MCol 𝒢)
    (h : v ≠ a) : alt p a m v = ⟨(p.col v).out, 0⟩ := ite_eq_right h

noncomputable abbrev altBig {k : ℕ} (p : Piece (Col 𝒢) (Fin k) (Fin 0)) (a : Fin k) (m : MCol 𝒢) :
    SimpleGraph (Σ v, Fin ((alt p a m v).n + 1)) :=
  attach p.G (fun v => (alt p a m v).n) fun v => (alt p a m v).G

theorem alt_recover {k k' : ℕ} {p : Piece (Col 𝒢) (Fin k) (Fin 0)}
    {p' : Piece (Col 𝒢) (Fin k') (Fin 0)} (hp : IsBlock p.G) (hp' : IsBlock p'.G) {a b : Fin k}
    {a' b' : Fin k'} (hab : a ≠ b) (hab' : a' ≠ b') {m m' : MCol 𝒢} (hcol : p.col a = p'.col a')
    (Φ : altBig p a m ≃g altBig p' a' m')
    (hb : Φ (rt _ b) = rt _ b') (hu : Φ ⟨a, (alt p a m a).u⟩ = ⟨a', (alt p' a' m' a').u⟩) :
    m = m' ∧ ∃ i : Piece.Iso p p', i.e a = a' ∧ i.e b = b' := by
  have hc := fun v => (alt p a m v).conn
  have hc' := fun v => (alt p' a' m' v).conn
  obtain ⟨e, he, hφ⟩ := recover_of_core hc Φ fun x => by
    rw [← core2_attach hp hc hab (alt p a m a).u, ← core2_attach hp' hc' hab' (alt p' a' m' a').u,
      ← hb, ← hu]
    refine ⟨Core2.map_iso Φ, fun h => ?_⟩
    have := Core2.map_iso Φ.symm h
    simpa using this
  have hea : e a = a' := by
    obtain ⟨φ, -, h1⟩ := hφ a
    exact congrArg Sigma.fst ((h1 _).symm.trans hu)
  have heb : e b = b' := by
    obtain ⟨φ, -, h1⟩ := hφ b
    exact congrArg Sigma.fst ((h1 _).symm.trans hb)
  subst hea
  subst heb
  constructor
  · obtain ⟨φ, h0, h1⟩ := hφ a
    have h2 := eq_of_heq (Sigma.mk.inj ((h1 _).symm.trans hu)).2
    have : (alt p a m a) ≈ (alt p' (e a) m' (e a)) := ⟨φ, h0, h2⟩
    rw [alt_same, alt_same] at this
    exact Quotient.out_equiv_out.1 this
  · refine ⟨⟨e, he, fun _ x => x.elim0, fun v => ?_⟩, rfl, rfl⟩
    by_cases hv : v = a
    · rw [hv, hcol]
    · obtain ⟨φ, h0, -⟩ := hφ v
      have : (alt p a m v).toRG ≈ (alt p' (e a) m' (e v)).toRG := ⟨φ, h0⟩
      rw [alt_ne _ _ hv, alt_ne _ _ (fun h => hv (e.injective h))] at this
      exact Quotient.out_equiv_out.1 this

theorem altBig_mem {k : ℕ} {p : Piece (Col 𝒢) (Fin k) (Fin 0)} (h : p.Real 𝒢) (a : Fin k)
    (m : MCol 𝒢) : 𝒢.mem (altBig p a m) := by
  refine 𝒢.attach_mem _ _ _ ?_ fun v => (alt p a m v).mem
  obtain ⟨V, _, K, f, hK, -, h1, -⟩ := h
  exact 𝒢.of_embed ⟨fun u => f (.inl u), fun a b h => Sum.inl_injective (f.injective h)⟩
    (fun _ _ h => (h1 _ _).1 h) hK

theorem altBig_card {k : ℕ} (p : Piece (Col 𝒢) (Fin k) (Fin 0)) (a : Fin k) (m : MCol 𝒢)
    (x : ℝ≥0∞) : p.wt x * x ^ m.size
      = x ^ Nat.card (Σ v, Fin ((alt p a m v).n + 1)) * x ^ (p.col a).size := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.prod_pow_eq_pow_sum, Piece.wt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ (fun v => x ^ ((alt p a m v).n + 1)) (Finset.mem_univ a)]
  have h1 : ∏ v ∈ Finset.univ.erase a, x ^ ((alt p a m v).n + 1)
      = ∏ v ∈ Finset.univ.erase a, x ^ (p.col v).size := by
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [alt_ne _ _ (Finset.ne_of_mem_erase hv), ← Col.size_out]
  rw [h1, alt_same, MCol.size_out]
  ring

/-! ### The marked graphs have finite weight below `r` -/

theorem tsum_mcol (w : ℕ → ℝ≥0∞) :
    ∑' m : MCol 𝒢, w m.size ≤ ∑' c : Col 𝒢, (c.size : ℝ≥0∞) * w c.size := by
  classical
  let c : MCol 𝒢 → Col 𝒢 := fun m => Quotient.mk _ m.out.toRG
  have hφ : ∀ m, ∃ φ : m.out.G ≃g (Quotient.out (c m)).G, φ 0 = 0 := fun m =>
    (Quotient.exact (Quotient.out_eq (c m)).symm : m.out.toRG ≈ (Quotient.out (c m)))
  choose φ h0 using hφ
  let F : MCol 𝒢 → Σ c : Col 𝒢, Fin ((Quotient.out c).n + 1) := fun m => ⟨c m, φ m m.out.u⟩
  have hF : Function.Injective F := by
    intro m m' h
    have key : ∀ (d : Col 𝒢) (ψ : m'.out.G ≃g (Quotient.out d).G), ψ 0 = 0 →
        (⟨c m, φ m m.out.u⟩ : Σ c : Col 𝒢, Fin ((Quotient.out c).n + 1)) = ⟨d, ψ m'.out.u⟩ →
        m = m' := by
      intro d ψ hψ h
      obtain ⟨h1, h2⟩ := Sigma.mk.inj h
      subst h1
      have h3 := eq_of_heq h2
      refine Quotient.out_equiv_out.1 ⟨(φ m).trans ψ.symm, ?_, ?_⟩
      · change ψ.symm (φ m 0) = 0
        rw [h0, ← hψ]; exact ψ.symm_apply_apply 0
      · change ψ.symm (φ m _) = _
        rw [h3]; exact ψ.symm_apply_apply _
    exact key _ (φ m') (h0 m') h
  have hs : ∀ m, m.size = (F m).1.size := fun m => by rw [← MCol.size_out]; rfl
  calc ∑' m : MCol 𝒢, w m.size = ∑' m, (fun y : Σ c : Col 𝒢, Fin ((Quotient.out c).n + 1) =>
        w y.1.size) (F m) := tsum_congr fun m => by rw [hs m]
    _ ≤ ∑' y : Σ c : Col 𝒢, Fin ((Quotient.out c).n + 1), w y.1.size :=
        ENNReal.tsum_comp_le_tsum_of_injective hF fun y => w y.1.size
    _ = _ := by
        rw [ENNReal.tsum_sigma']
        refine tsum_congr fun c => ?_
        rw [tsum_fintype]
        change ∑ _b : Fin ((Quotient.out c).n + 1), w c.size = _
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        congr 2
        exact Col.size_out c

theorem mcol_finite {r s : ℝ≥0∞} (hs : s < 1) (hR : ∑' c : Col 𝒢, r ^ c.size ≠ ⊤) :
    ∑' m : MCol 𝒢, (s * r) ^ m.size ≠ ⊤ := by
  have hsum : ∑' n : ℕ, (n : ℝ≥0∞) * s ^ n ≠ ⊤ := by
    have h1 : s ≠ ⊤ := hs.ne_top
    have h2 : Summable fun n : ℕ => (n : ℝ) ^ 1 * s.toReal ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal h1 ENNReal.one_ne_top).2 hs)
    have h3 := h2.tsum_ofReal_ne_top
    convert h3 using 3 with n
    rw [pow_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h1]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum hR) ((tsum_mcol fun n => (s * r) ^ n).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun c => ?_
  rw [mul_pow, ← mul_assoc]
  gcongr
  exact ENNReal.le_tsum (f := fun n : ℕ => (n : ℝ≥0∞) * s ^ n) c.size

/-! ### The inequality -/

/-- Ordered pairs of distinct vertices of a piece, up to its automorphisms. -/
abbrev OrbP {C U τ : Type} (p : Piece C U τ) : Type :=
  Quot fun o o' : {o : U × U // o.1 ≠ o.2} =>
    ∃ i : Piece.Iso p p, i.e o.1.1 = o'.1.1 ∧ i.e o.1.2 = o'.1.2

/-- Decorated blocks with an ordered pair of distinct vertices, up to isomorphism. -/
abbrev Pairs (𝒢 : GClass) : Type := Σ (x : Σ k, Blk 𝒢 k), OrbP (Quotient.out x.2.1)

theorem pairs_mul (x : ℝ≥0∞) :
    (∑' d : Pairs 𝒢, d.1.2.1.wt x) * ∑' m : MCol 𝒢, x ^ m.size
      ≤ (∑' m : MCol 𝒢, x ^ m.size) * ∑' c : Col 𝒢, x ^ c.size := by
  classical
  let p := fun d : Pairs 𝒢 => Quotient.out d.1.2.1
  let a := fun d : Pairs 𝒢 => d.2.out.1.1
  let b := fun d : Pairs 𝒢 => d.2.out.1.2
  have hab : ∀ d, a d ≠ b d := fun d => d.2.out.2
  have hreal : ∀ d, (p d).Real 𝒢 := fun d => d.1.2.out_real
  have hblock : ∀ d, IsBlock (p d).G := fun d => by
    have : Nonempty (Fin d.1.1) := ⟨a d⟩
    exact (hreal d).block
  have hy := fun z : Pairs 𝒢 × MCol 𝒢 => exists_mrg (altBig_mem (hreal z.1) (a z.1) z.2)
    (attach_connected (hblock z.1).2.1 fun v => (alt (p z.1) (a z.1) z.2 v).conn)
    (rt _ (b z.1)) ⟨a z.1, (alt (p z.1) (a z.1) z.2 (a z.1)).u⟩
  choose y hyn Φ hΦb hΦu using hy
  let F : Pairs 𝒢 × MCol 𝒢 → MCol 𝒢 × Col 𝒢 := fun z =>
    (Quotient.mk _ (y z), (p z.1).col (a z.1))
  have hF : Function.Injective F := by
    rintro ⟨d, m⟩ ⟨d', m'⟩ h
    have h1 : y (d, m) ≈ y (d', m') := Quotient.exact (congrArg Prod.fst h)
    have h2 : (p d).col (a d) = (p d').col (a d') := congrArg Prod.snd h
    obtain ⟨ψ, h0, hu⟩ := h1
    obtain ⟨rfl, i, hia, hib⟩ := alt_recover (hblock d) (hblock d') (hab d) (hab d') h2
      ((Φ (d, m)).trans (ψ.trans (Φ (d', m')).symm))
      (by
        change (Φ (d', m')).symm (ψ (Φ (d, m) _)) = _
        rw [hΦb, h0, ← hΦb (d', m')]
        exact (Φ (d', m')).symm_apply_apply _)
      (by
        change (Φ (d', m')).symm (ψ (Φ (d, m) _)) = _
        rw [hΦu, hu, ← hΦu (d', m')]
        exact (Φ (d', m')).symm_apply_apply _)
    congr 1
    obtain ⟨⟨k, c⟩, o⟩ := d
    obtain ⟨⟨k', c'⟩, o'⟩ := d'
    obtain rfl : k = k' := by simpa using Fintype.card_congr i.e
    obtain rfl : c = c' := Subtype.ext (by
      rw [← Quotient.out_eq c.1, ← Quotient.out_eq c'.1]; exact Quotient.sound ⟨i⟩)
    congr 1
    rw [← Quot.out_eq o, ← Quot.out_eq o']
    exact Quot.sound ⟨i, hia, hib⟩
  have hw : ∀ z : Pairs 𝒢 × MCol 𝒢, z.1.1.2.1.wt x * x ^ z.2.size
      = x ^ (F z).1.size * x ^ (F z).2.size := by
    intro z
    have h1 : z.1.1.2.1.wt x = (p z.1).wt x := by
      conv_lhs => rw [← Quotient.out_eq z.1.1.2.1]
      rfl
    rw [h1, altBig_card (p z.1) (a z.1) z.2 x, ← hyn z]
    rfl
  calc _ = ∑' z : Pairs 𝒢 × MCol 𝒢, z.1.1.2.1.wt x * x ^ z.2.size := by
        rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
        exact tsum_congr fun d => ENNReal.tsum_mul_left.symm
    _ = ∑' z, (fun q : MCol 𝒢 × Col 𝒢 => x ^ q.1.size * x ^ q.2.size) (F z) := tsum_congr hw
    _ ≤ ∑' q : MCol 𝒢 × Col 𝒢, x ^ q.1.size * x ^ q.2.size :=
        ENNReal.tsum_comp_le_tsum_of_injective hF fun q : MCol 𝒢 × Col 𝒢 =>
          x ^ q.1.size * x ^ q.2.size
    _ = _ := by
        rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
        refine tsum_congr fun d => ?_
        change ∑' c : Col 𝒢, x ^ d.size * x ^ c.size = _
        exact ENNReal.tsum_mul_left

/-- Two vertices in different orbits are a pair of distinct vertices. -/
theorem pairs_ge (x : ℝ≥0∞) :
    ∑' k, ∑' c : Blk 𝒢 k, ((c.orbits * (c.orbits - 1) : ℕ) : ℝ≥0∞) * c.1.wt x
      ≤ ∑' d : Pairs 𝒢, d.1.2.1.wt x := by
  classical
  rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun c => ?_
  let O := Orb (Quotient.out c.1)
  have : Fintype O := Fintype.ofFinite _
  let F : {o : O × O // o.1 ≠ o.2} → OrbP (Quotient.out c.1) := fun o =>
    Quot.mk _ ⟨(o.1.1.out, o.1.2.out), fun h => o.2 (by
      rw [← Quot.out_eq o.1.1, ← Quot.out_eq o.1.2]; exact congrArg _ h)⟩
  let G : OrbP (Quotient.out c.1) → O × O :=
    Quot.lift (fun o => (Quot.mk _ o.1.1, Quot.mk _ o.1.2)) fun _ _ ⟨i, h1, h2⟩ =>
      Prod.ext (Quot.sound ⟨i, h1⟩) (Quot.sound ⟨i, h2⟩)
  have hF : Function.Injective F := fun o o' h => Subtype.ext (by
    have h1 : ∀ o, G (F o) = o.1 := fun o => Prod.ext (Quot.out_eq _) (Quot.out_eq _)
    rw [← h1 o, ← h1 o', h])
  refine le_trans (le_of_eq ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective hF fun _ => c.1.wt x)
  rw [tsum_fintype (L := .unconditional _), Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  congr 2
  have h1 : Fintype.card {o : O × O // o.1 ≠ o.2} = (Finset.univ : Finset O).offDiag.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext o
    simp [Finset.mem_offDiag]
  rw [h1, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]
  have : Fintype.card O = c.orbits := Nat.card_eq_fintype_card.symm
  rw [this]

theorem tsum_le_of_scale {ι : Type} (n : ι → ℕ) (w : ι → ℝ≥0∞) {B : ℝ≥0∞}
    (h : ∀ s : ℝ≥0∞, s < 1 → s ≠ 0 → ∑' i, s ^ n i * w i ≤ B) : ∑' i, w i ≤ B := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have h1 : Tendsto (fun s : ℝ≥0∞ => ∑ i ∈ F, s ^ n i * w i) (𝓝[<] 1) (𝓝 (∑ i ∈ F, w i)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h2 : Tendsto (fun s : ℝ≥0∞ => s ^ n i) (𝓝[<] 1) (𝓝 1) := by
      have := ((ENNReal.continuous_pow (n i)).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa using this
    simpa using ENNReal.Tendsto.mul_const h2 (.inl one_ne_zero) (b := w i)
  have : (𝓝[<] (1 : ℝ≥0∞)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (one_ne_zero (α := ℝ≥0∞)))] with s hs hs0
  exact (ENNReal.sum_le_tsum F).trans (h s hs hs0)

/-- The number of vertices of the decorated graph. -/
noncomputable def PCl.total {N q : ℕ} : PCl 𝒢 N q → ℕ :=
  Quotient.lift (fun p => ∑ u, (p.col u).size) (fun _ _ ⟨i⟩ =>
    Fintype.sum_equiv i.e _ _ (fun u => by rw [i.col]))

theorem PCl.wt_eq {N q : ℕ} (x : ℝ≥0∞) (c : PCl 𝒢 N q) : c.wt x = x ^ c.total := by
  induction c using Quotient.inductionOn with
  | h p =>
    change ∏ u, x ^ (p.col u).size = x ^ ∑ u, (p.col u).size
    rw [Finset.prod_pow_eq_pow_sum]

/-- **[Lemma 5(a)]** The decorated blocks with an ordered pair of distinct vertices weigh at most as
much as the rooted graphs. -/
theorem pairMoment (𝒢 : GClass) (r : ℝ≥0∞) (hR : ∑' c : Col 𝒢, r ^ c.size ≠ ⊤) :
    ∑' d : Pairs 𝒢, d.1.2.1.wt r ≤ ∑' c : Col 𝒢, r ^ c.size := by
  classical
  -- the inequality below `r`
  have below : ∀ s : ℝ≥0∞, s < 1 → s * r ≠ 0 →
      ∑' d : Pairs 𝒢, d.1.2.1.wt (s * r) ≤ ∑' c : Col 𝒢, (s * r) ^ c.size := by
    intro s hs h0
    rcases isEmpty_or_nonempty (Pairs 𝒢) with h | ⟨⟨d⟩⟩
    · simp
    have hM := mcol_finite hs hR
    have hM0 : ∑' m : MCol 𝒢, (s * r) ^ m.size ≠ 0 := by
      let m : MCol 𝒢 := Quotient.mk _ ⟨((Quotient.out d.1.2.1).col d.2.out.1.1).out, 0⟩
      exact fun h => pow_ne_zero _ h0 (ENNReal.tsum_eq_zero.1 h m)
    have := pairs_mul (𝒢 := 𝒢) (s * r)
    rw [mul_comm] at this
    exact (ENNReal.mul_le_mul_iff_right hM0 hM).1 this
  by_cases hr0 : r = 0
  · subst hr0
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun d => ?_) zero_le
    have : (p : Piece (Col 𝒢) (Fin d.1.1) (Fin 0)) → p.wt 0 = 0 := fun p => by
      refine Finset.prod_eq_zero (Finset.mem_univ d.2.out.1.1) ?_
      rw [← Col.size_out]
      exact zero_pow (Nat.succ_ne_zero _)
    rw [← Quotient.out_eq d.1.2.1]
    exact this _
  -- let `s` tend to `1`
  refine tsum_le_of_scale (fun d => d.1.2.1.total) _ fun s hs hs0 => ?_
  calc _ = ∑' d : Pairs 𝒢, d.1.2.1.wt (s * r) :=
        tsum_congr fun d => by simp only [PCl.wt_eq, mul_pow]
    _ ≤ _ := below s hs (mul_ne_zero hs0 hr0)
    _ ≤ _ := ENNReal.tsum_le_tsum fun c => by
        gcongr
        exact mul_le_of_le_one_left zero_le hs.le

/-- **[Lemma 5(b), (4.1)]** -/
theorem orbitMoment (𝒢 : GClass) (r : ℝ≥0∞) : OrbitMoment 𝒢 r :=
  fun hR => (pairs_ge r).trans (pairMoment 𝒢 r hR)

end BTW
