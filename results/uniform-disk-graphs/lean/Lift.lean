/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The curve of a region as a closed curve, and its lift to the universal cover of the 3-manifold.
-/
import Drawn
import Cover
import Count

open Set Topology

namespace DiskGraphs

section Wrap

variable {X Y : Type*} [TopologicalSpace X]

/-- The closed curve that runs through the path `g` on `[0, L]`. -/
noncomputable def wrap (g : ℝ → X) (L : ℝ) : UnitAddCircle → X :=
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  AddCircle.liftIco 1 0 fun t => g (L * t)

theorem wrap_Ico {g : ℝ → Y} {L t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : wrap g L t = g (L * t) := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  exact AddCircle.liftIco_coe_apply (by rwa [zero_add])

theorem wrap_apply {g : ℝ → Y} {L t : ℝ} (h : g 0 = g L) (ht : t ∈ Icc (0 : ℝ) 1) :
    wrap g L t = g (L * t) := by
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · have : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_period]; rfl
    rw [this, wrap_Ico (by norm_num), mul_zero, mul_one, h]
  · exact wrap_Ico ⟨ht.1, h1⟩

theorem wrap_at {g : ℝ → Y} {L s : ℝ} (hL : 0 < L) (h : g 0 = g L) (hs : s ∈ Icc 0 L) :
    wrap g L ((s / L : ℝ) : UnitAddCircle) = g s := by
  rw [wrap_apply h ⟨div_nonneg hs.1 hL.le, (div_le_one hL).2 hs.2⟩, mul_div_cancel₀ _ hL.ne']

theorem wrap_surj {g : ℝ → Y} {L : ℝ} (hL : 0 < L) (θ : UnitAddCircle) :
    ∃ s ∈ Ico 0 L, θ = ((s / L : ℝ) : UnitAddCircle) ∧ wrap g L θ = g s := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) (0 + 1), (t : UnitAddCircle) = θ := by
    have := (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).symm ▸ mem_univ θ
    exact this
  rw [zero_add] at ht
  refine ⟨L * t, ⟨mul_nonneg hL.le ht.1, by nlinarith [ht.2]⟩, ?_, wrap_Ico ht⟩
  rw [mul_div_cancel_left₀ _ hL.ne']

theorem wrap_cont {g : ℝ → X} {L : ℝ} (hL : 0 < L) (hg : ContinuousOn g (Icc 0 L))
    (h : g 0 = g L) : Continuous (wrap g L) := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  refine AddCircle.liftIco_continuous (by simp [h]) ?_
  refine hg.comp (by fun_prop) fun t ht => ?_
  rw [zero_add] at ht
  exact ⟨mul_nonneg hL.le ht.1, by nlinarith [ht.2]⟩

theorem wrap_range {g : ℝ → Y} {L : ℝ} (hL : 0 < L) : range (wrap g L) = g '' Ico 0 L := by
  ext y
  constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨s, hs, -, e⟩ := wrap_surj (g := g) hL θ
    exact ⟨s, hs, e.symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨((s / L : ℝ) : UnitAddCircle), by
      rw [wrap_Ico ⟨div_nonneg hs.1 hL.le, (div_lt_one hL).2 hs.2⟩, mul_div_cancel₀ _ hL.ne']⟩

theorem wrap_range' {g : ℝ → Y} {L : ℝ} (hL : 0 < L) (h : g 0 = g L) :
    range (wrap g L) = g '' Icc 0 L := by
  rw [wrap_range hL]
  refine subset_antisymm (image_mono Ico_subset_Icc_self) ?_
  rintro _ ⟨s, hs, rfl⟩
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · exact ⟨0, ⟨le_rfl, hL⟩, h⟩
  · exact ⟨s, ⟨hs.1, h1⟩, rfl⟩

theorem wrap_inj {g : ℝ → Y} {L : ℝ} (hL : 0 < L) (hg : InjOn g (Ico 0 L)) :
    Function.Injective (wrap g L) := by
  intro θ θ' e
  obtain ⟨s, hs, r, e1⟩ := wrap_surj (g := g) hL θ
  obtain ⟨s', hs', r', e1'⟩ := wrap_surj (g := g) hL θ'
  rw [r, r', hg hs hs' (by rw [← e1, ← e1', e])]

theorem wrap_map {Z : Type*} (f : Y → Z) {g : ℝ → Y} {L : ℝ} (hL : 0 < L) (θ : UnitAddCircle) :
    f (wrap g L θ) = wrap (fun t => f (g t)) L θ := by
  obtain ⟨s, hs, r, e⟩ := wrap_surj (g := g) hL θ
  obtain ⟨t, ht⟩ : ∃ t, t = s / L := ⟨_, rfl⟩
  have m : t ∈ Ico (0 : ℝ) 1 := by
    rw [ht]; exact ⟨div_nonneg hs.1 hL.le, (div_lt_one hL).2 hs.2⟩
  rw [r, ← ht, wrap_Ico m, wrap_Ico m]

theorem wrap_congr {g g' : ℝ → Y} {L : ℝ} (hL : 0 < L) (h : EqOn g g' (Ico 0 L)) :
    wrap g L = wrap g' L := by
  funext θ
  obtain ⟨s, hs, r, e⟩ := wrap_surj (g := g) hL θ
  have m : s / L ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hs.1 hL.le, (div_lt_one hL).2 hs.2⟩
  rw [e, r, wrap_Ico m, mul_div_cancel₀ _ hL.ne', h hs]

end Wrap

section Lift

universe u

variable {S M E : Type u} [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace E]
  {p : E → M} {i : C(S, M)} {V : Type*} {d : Drawing V (deck p)} {C : Finset (ℕ × ℕ)} {v : V}
  {Φ : ℝ × ℝ → S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : ℝ → S} {γ' : ℝ → E} {L : ℝ} {z : ℕ}

/-- A lift of the curve `v` to the universal cover, next to a lift of the strip. The label of a
hit is the covering transformation that takes the lifted strip to the place where the lifted
curve crosses the guide. -/
structure Lifted (p : E → M) (i : C(S, M)) (d : Drawing V (deck p)) (v : V) (Φ : ℝ × ℝ → S)
    (Φ' : ℝ × ℝ → E) (ξ : ℕ → ℝ) (γ : ℝ → S) (γ' : ℝ → E) (L : ℝ) : Prop where
  strip_cont : ContinuousOn Φ' Strip
  strip : ∀ q ∈ Strip, p (Φ' q) = i (Φ q)
  cont : Continuous γ'
  lift : ∀ t, p (γ' t) = i (γ t)
  closed : γ' 0 = γ' L
  label : ∀ u, d.Hit v u → γ' (d.pl u) = d.H v (d.pl u) • Φ' (ξ u, 0)

/-- The strips along the lifted curve. -/
def strips (d : Drawing V (deck p)) (v : V) (Φ' : ℝ × ℝ → E) (u : ℕ) (q : ℝ × ℝ) : E :=
  d.H v (d.pl u) • Φ' q

theorem Lifted.track (hp : IsCoveringMap p) (Q : Track d v (fun _ => Φ) ξ γ L)
    (R : Lifted p i d v Φ Φ' ξ γ γ' L) : Track d v (strips d v Φ') ξ γ' L where
  strip_cont u := (continuous_const_smul _).comp_continuousOn R.strip_cont
  coord := Q.coord
  coord_lt := Q.coord_lt
  len := Q.len
  cont := R.cont
  place_lt := Q.place_lt
  fiber u hu := by
    have mem : ∀ s ∈ Ioo (-2 : ℝ) 2, (ξ u, sg (d.up u) * s) ∈ Strip := by
      intro s hs
      refine ⟨Q.coord _ hu.1, ?_⟩
      rcases sg_cases (d.up u) with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] <;> constructor <;>
        simp only <;> linarith [hs.1, hs.2]
    have := hp.eqOn_of_comp_eqOn (s := Ioo (-2 : ℝ) 2) (g₁ := fun s => γ' (d.pl u + s))
      (g₂ := fun s => strips d v Φ' u (ξ u, sg (d.up u) * s)) isPreconnected_Ioo
      (R.cont.comp (by fun_prop)).continuousOn
      (((continuous_const_smul _).comp_continuousOn R.strip_cont).comp (by fun_prop) mem)
      (fun s hs => by
        simp only [Function.comp, strips]
        rw [R.lift, deck_proj (p := p), R.strip _ (mem s hs), Q.fiber u hu s hs])
      (a := 0) (by norm_num) (by
        simp only [strips, add_zero, mul_zero]; exact R.label u hu)
    exact fun s hs => this hs

theorem strips_chord (h : d.Ok C v) :
    ∀ c, On d C v c → strips d v Φ' c.1 = strips d v Φ' c.2 := by
  intro c hc
  obtain ⟨-, -, -, e⟩ := h.chord c hc.1 hc.2
  funext q
  simp only [strips, e]

/-- The lift of the curve of a region. -/
theorem drawn_lift (P : Places d v) (Q : Track d v (fun _ => Φ) ξ γ L)
    (R : Lifted p i d v Φ Φ' ξ γ γ' L) (h : d.Ok C v) {t : ℝ} (ht : t ∈ Icc 0 L) :
    p (drawn d (strips d v Φ') ξ γ' L C v z t) = i (drawn d (fun _ => Φ) ξ γ L C v z t) := by
  by_cases k : ∃ c, d.Cap C v z c ∧ t ∈ CutC d z c
  · obtain ⟨c, hc, mt⟩ := k
    have oc : On d C v c := ⟨hc.1, hc.2.1⟩
    obtain ⟨-, -, -, -, -, l, l'⟩ := chord_facts P Q h oc
    rw [drawn_cap P h hc mt, drawn_cap P h hc mt]
    obtain ⟨a, b⟩ := capX_mem P Q h oc mt ht
    have p1 := Q.coord _ (l.trans l')
    have p2 := Q.coord _ l'
    obtain ⟨y0, y1⟩ := dep_mem p1.1 p2.2 a b
    have m := strip_mem (d.Above c z) y0 y1 (x := capX d ξ L z c t) (by linarith) (by linarith)
    have e1 := capPath_eq (z := z) P Q h oc t
    have e2 : capPath d (strips d v Φ') ξ L z c t = strips d v Φ' c.1 (capX d ξ L z c t,
        sg (d.Above c z) * (1 - dep (ξ c.1) (ξ c.2) (capX d ξ L z c t))) := by
      have k := Q.coord_lt _ _ l l'
      unfold capPath capX
      split_ifs with i <;> rcases e_cases (d := d) c with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
        first | rw [capPt_eq k] | rw [capPt_eq' k]
    rw [e1, e2]
    simp only [strips]
    rw [deck_proj (p := p), R.strip _ m]
  · push Not at k
    rw [drawn_off k, drawn_off k, R.lift]

/-- The curve of the region of `z`, as a closed curve on the surface. -/
noncomputable def region (d : Drawing V (deck p)) (Φ : ℝ × ℝ → S) (ξ : ℕ → ℝ) (γ : ℝ → S)
    (L : ℝ) (C : Finset (ℕ × ℕ)) (v : V) (z : ℕ) : UnitAddCircle → S :=
  wrap (drawn d (fun _ => Φ) ξ γ L C v z) L

/-- Its lift. -/
noncomputable def region' (d : Drawing V (deck p)) (Φ' : ℝ × ℝ → E) (ξ : ℕ → ℝ) (γ' : ℝ → E)
    (L : ℝ) (C : Finset (ℕ × ℕ)) (v : V) (z : ℕ) : UnitAddCircle → E :=
  wrap (drawn d (strips d v Φ') ξ γ' L C v z) L

/-- What the drawing of one curve provides, when the curve crosses the guide in opposite
directions at the ends of every chord. -/
structure Region (d : Drawing V (deck p)) (Φ : ℝ × ℝ → S) (Φ' : ℝ × ℝ → E) (ξ : ℕ → ℝ)
    (γ : ℝ → S) (γ' : ℝ → E) (L : ℝ) (C : Finset (ℕ × ℕ)) (v : V) (z : ℕ) : Prop where
  cont : Continuous (region d Φ ξ γ L C v z)
  cont' : Continuous (region' d Φ' ξ γ' L C v z)
  lift : ∀ θ, p (region' d Φ' ξ γ' L C v z θ) = i (region d Φ ξ γ L C v z θ)
  inj : Function.Injective (region d Φ ξ γ L C v z)
  closed : drawn d (fun _ => Φ) ξ γ L C v z 0 = drawn d (fun _ => Φ) ξ γ L C v z L
  closed' : drawn d (strips d v Φ') ξ γ' L C v z 0 = drawn d (strips d v Φ') ξ γ' L C v z L

theorem region_facts (hp : IsCoveringMap p) (P : Places d v) (Q : Position d v Φ ξ γ L)
    (R : Lifted p i d v Φ Φ' ξ γ γ' L) (h : d.Ok C v)
    (hs : ∀ c, On d C v c → (d.up c.1 ↔ ¬ d.up c.2)) :
    Region (i := i) d Φ Φ' ξ γ γ' L C v z := by
  have T := R.track hp Q.toTrack
  have hL := Q.len
  have c1 := drawn_closed (z := z) P Q.toTrack h Q.closed
  have c2 := drawn_closed (z := z) P T h R.closed
  refine ⟨wrap_cont hL (drawn_cont P Q.toTrack h (fun _ _ => rfl) hs) c1,
    wrap_cont hL (drawn_cont P T h (strips_chord h) hs) c2, fun θ => ?_,
    wrap_inj hL (drawn_inj P Q h), c1, c2⟩
  unfold region region'
  obtain ⟨s, hs, r, e⟩ := wrap_surj (g := drawn d (fun _ => Φ) ξ γ L C v z) hL θ
  have m : s / L ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hs.1 hL.le, (div_lt_one hL).2 hs.2⟩
  rw [e, r, wrap_Ico m, mul_div_cancel₀ _ hL.ne']
  exact drawn_lift P Q.toTrack R h (Ico_subset_Icc_self hs)

end Lift

end DiskGraphs
