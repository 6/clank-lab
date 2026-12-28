import CdTwo.Main

/-!
The groups of the paper, without a choice of paths. `loops X b` is the group of classes of edge
loops at the vertex `b`, and `levelLoops X b` consists of the loops of signed length zero. They are
identified with the groups `H` and `N` of `Based`, and `loops X b` with the group of deck
transformations of the universal cover.
-/

open Finset

namespace CdTwo

variable {ι : Type} [LinearOrder ι]

/-! ### Edge loops -/

section defs

variable (X : Cx ι)

/-- The two ways round a square, one after the inverse of the other. -/
def squares : Set (FreeGroup X.Cube) :=
  {r | ∃ i j s, i ≠ j ∧ X.col s = {i, j} ∧ r = FreeGroup.of (X.d false j s) *
    FreeGroup.of (X.d true i s) * (FreeGroup.of (X.d false i s) * FreeGroup.of (X.d true j s))⁻¹}

/-- Classes of words in the edges. Two words that go round a square in the two ways are equal. -/
abbrev Words := PresentedGroup (squares X)

/-- The signed length of a word: every edge counts one, and its inverse minus one. -/
def height : Words X →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) (by
    rintro r ⟨i, j, s, -, -, rfl⟩; simp)

end defs

lemma Reach.inv {X : Cx ι} {a b : X.Cube} {w} (h : Reach X a b w) : Reach X b a w⁻¹ := by
  induction h with
  | nil => rw [inv_one]; exact .nil
  | @up i e w he _ ih =>
    have := Reach.down he .nil
    rw [one_mul] at this
    rw [mul_inv_rev]; exact this.trans ih
  | @down i e w he _ ih =>
    have := Reach.up he .nil
    rw [one_mul] at this
    rw [mul_inv_rev, inv_inv]; exact this.trans ih

/-- The fundamental group at `b`: classes of edge loops. -/
def loops (X : Cx ι) (b : X.Cube) : Subgroup (Words X) where
  carrier := {g | ∃ w, Reach X b b w ∧ PresentedGroup.mk _ w = g}
  one_mem' := ⟨1, .nil, map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact ⟨u * v, hu.trans hv, map_mul _ _ _⟩
  inv_mem' := by rintro _ ⟨u, hu, rfl⟩; exact ⟨u⁻¹, hu.inv, map_inv _ _⟩

/-- The classes of edge loops of signed length zero. -/
def levelLoops (X : Cx ι) (b : X.Cube) : Subgroup (Words X) := loops X b ⊓ (height X).ker

/-! ### Comparison with `Based` -/

namespace Comp

lemma tele {G : Type} [Group G] {x y x' y' : G} (h : x * y = x' * y') (p q u v : G) :
    p * x * u⁻¹ * (u * y * q⁻¹) = p * x' * v⁻¹ * (v * y' * q⁻¹) := by
  calc _ = p * (x * y) * q⁻¹ := by group
    _ = _ := by rw [h]; group

variable {X : Cx ι} (L : Low X) {b : X.Cube} (hb : X.col b = ∅)

omit hb in
lemma map_val_of (c : (comp L b).Cube) :
    FreeGroup.map Subtype.val (FreeGroup.of c) = FreeGroup.of c.1 := by simp

/-- The class in `X` of a word in the component. -/
def psi : FreeGroup (comp L b).Cube →* Words X :=
  (PresentedGroup.mk (squares X)).comp (FreeGroup.map Subtype.val)

lemma psi_of (c : (comp L b).Cube) :
    psi L (FreeGroup.of c) = PresentedGroup.mk _ (FreeGroup.of c.1) := by
  simp [psi]

lemma reach_val {v : (comp L b).Cube} {b' : (comp L b).Cube} {w} (h : Reach (comp L b) b' v w) :
    Reach X b'.1 v.1 (FreeGroup.map Subtype.val w) := by
  induction h with
  | nil => rw [map_one]; exact .nil
  | @up i e w he _ ih =>
    have mi : i ∈ X.col e.1 := by have : X.col e.1 = {i} := he; simp [this]
    rw [comp_d mi] at ih
    rw [comp_d mi, map_mul, map_val_of]; exact .up he ih
  | @down i e w he _ ih =>
    have mi : i ∈ X.col e.1 := by have : X.col e.1 = {i} := he; simp [this]
    rw [comp_d mi] at ih
    rw [comp_d mi, map_mul, map_inv, map_val_of]; exact .down he ih

lemma reach_lift (h0 : Conn₀ L b b) {v : X.Cube} {w} (h : Reach X b v w) :
    ∃ hv : Conn₀ L b v, ∃ w', Reach (comp L b) ⟨b, h0⟩ ⟨v, hv⟩ w' ∧
      FreeGroup.map Subtype.val w' = w := by
  induction h with
  | nil => exact ⟨h0, 1, .nil, map_one _⟩
  | @up i e w he _ ih =>
    obtain ⟨hv, w', hw', e'⟩ := ih
    have mi : i ∈ X.col e := by simp [he]
    have hc : Conn₀ L b e := (conn_d mi).mp hv
    have e0 : (comp L b).d false i ⟨e, hc⟩ = ⟨X.d false i e, hv⟩ := Subtype.ext (comp_d mi)
    have e1 : (comp L b).d true i ⟨e, hc⟩ = ⟨X.d true i e, (conn_d mi).mpr hc⟩ :=
      Subtype.ext (comp_d mi)
    have := Reach.up (X := comp L b) (e := ⟨e, hc⟩) he (by rw [e0]; exact hw')
    rw [e1] at this
    exact ⟨_, _, this, by rw [map_mul, map_val_of, e']⟩
  | @down i e w he _ ih =>
    obtain ⟨hv, w', hw', e'⟩ := ih
    have mi : i ∈ X.col e := by simp [he]
    have hc : Conn₀ L b e := (conn_d mi).mp hv
    have e0 : (comp L b).d true i ⟨e, hc⟩ = ⟨X.d true i e, hv⟩ := Subtype.ext (comp_d mi)
    have e1 : (comp L b).d false i ⟨e, hc⟩ = ⟨X.d false i e, (conn_d mi).mpr hc⟩ :=
      Subtype.ext (comp_d mi)
    have := Reach.down (X := comp L b) (e := ⟨e, hc⟩) he (by rw [e0]; exact hw')
    rw [e1] at this
    exact ⟨_, _, this, by rw [map_mul, map_inv, map_val_of, e']⟩

open Classical in
/-- From words in `X` to the group `H` of the component. -/
noncomputable def toH : Words X →* (based L hb).H :=
  PresentedGroup.toGroup (f := fun c => if h : Conn₀ L b c then (based L hb).g ⟨c, h⟩ else 1) (by
    rintro r ⟨i, j, s, hij, hs, rfl⟩
    have mi : i ∈ X.col s := by simp [hs]
    have mj : j ∈ X.col s := by simp [hs]
    rw [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one]
    simp only [FreeGroup.lift_apply_of]
    by_cases h : Conn₀ L b s
    · have hd : ∀ {k} (_ : k ∈ X.col s) ε, (if h : Conn₀ L b (X.d ε k s) then
          (based L hb).g ⟨X.d ε k s, h⟩ else 1) = (based L hb).g ((comp L b).d ε k ⟨s, h⟩) :=
        fun {k} hk ε => by
          rw [dite_eq_left ((conn_d hk).mpr h)]
          exact congrArg _ (Subtype.ext (comp_d (c := ⟨s, h⟩) hk).symm)
      rw [hd mi, hd mj, hd mi, hd mj]
      exact (based L hb).g_sq (s := ⟨s, h⟩) hij hs
    · have hd : ∀ {k} (_ : k ∈ X.col s) ε, (if h : Conn₀ L b (X.d ε k s) then
          (based L hb).g ⟨X.d ε k s, h⟩ else 1) = 1 := fun {k} hk ε =>
        dite_eq_right fun h' => h ((conn_d hk).mp h')
      rw [hd mi, hd mj, hd mi, hd mj])

lemma toH_psi (w) : toH L hb (psi L w) = (based L hb).cl w := by
  have : (toH L hb).comp (psi L) = (based L hb).cl := by
    refine FreeGroup.ext_hom _ _ fun c => ?_
    rw [MonoidHom.comp_apply, psi_of]
    exact (PresentedGroup.toGroup.of _).trans (dite_eq_left c.2)
  exact DFunLike.congr_fun this w

/-- The class of the chosen path. -/
noncomputable def P (v : (comp L b).Cube) : Words X := psi L ((based L hb).wd v)

lemma P_b : P L hb (based L hb).b = 1 := by rw [P, (based L hb).wd_b, map_one]

open Classical in
/-- The loop that runs through an edge along the chosen paths. -/
noncomputable def F (c : (comp L b).Cube) : Words X := if h : ∃ i, (comp L b).col c = {i} then
  P L hb ((comp L b).d false h.choose c) * psi L (FreeGroup.of c) *
    (P L hb ((comp L b).d true h.choose c))⁻¹ else 1

lemma F_e {i : ι} {c : (comp L b).Cube} (h : (comp L b).col c = {i}) : F L hb c =
    P L hb ((comp L b).d false i c) * psi L (FreeGroup.of c) *
      (P L hb ((comp L b).d true i c))⁻¹ := by
  have ex : ∃ i, (comp L b).col c = {i} := ⟨i, h⟩
  have : ex.choose = i := singleton_injective (ex.choose_spec.symm.trans h)
  unfold F; rw [dite_eq_left ex, this]

lemma F_path {v : (comp L b).Cube} {w} (h : Reach (comp L b) (based L hb).b v w) :
    FreeGroup.lift (F L hb) w = psi L w * (P L hb v)⁻¹ := by
  induction h with
  | nil => rw [map_one, map_one, P_b, inv_one, mul_one]
  | up he _ ih => rw [map_mul, map_mul, ih, FreeGroup.lift_apply_of, F_e L hb he]; group
  | down he _ ih =>
    rw [map_mul, map_mul, ih, map_inv, map_inv, FreeGroup.lift_apply_of, F_e L hb he]; group

/-- From the group `H` of the component to words in `X`. -/
noncomputable def ofH : (based L hb).H →* Words X := (based L hb).lift (F L hb) (by
  intro r hr
  cases hr with
  | @junk c hc => rw [FreeGroup.lift_apply_of]; exact dite_eq_right (not_exists.mpr hc)
  | @sq i j s hij hs =>
    have mi : i ∈ (comp L b).col s := by rw [hs]; simp
    have mj : j ∈ (comp L b).col s := by rw [hs]; simp
    rw [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one]
    simp only [FreeGroup.lift_apply_of]
    rw [F_e L hb (Based.pair_faces hij hs false).2, F_e L hb (Based.pair_faces hij hs true).1,
      F_e L hb (Based.pair_faces hij hs false).1, F_e L hb (Based.pair_faces hij hs true).2,
      (comp L b).d_comm false false i j s mi mj hij, (comp L b).d_comm true false i j s mi mj hij,
      (comp L b).d_comm false true i j s mi mj hij, (comp L b).d_comm true true i j s mi mj hij]
    have hq : psi L (FreeGroup.of ((comp L b).d false j s)) *
        psi L (FreeGroup.of ((comp L b).d true i s)) =
        psi L (FreeGroup.of ((comp L b).d false i s)) *
        psi L (FreeGroup.of ((comp L b).d true j s)) := by
      have := PresentedGroup.one_of_mem (rels := squares X) ⟨i, j, s.1, hij, hs, rfl⟩
      rw [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one] at this
      rw [psi_of, psi_of, psi_of, psi_of, comp_d (c := s) mi, comp_d (c := s) mi,
        comp_d (c := s) mj, comp_d (c := s) mj]
      exact this
    exact tele hq _ _ _ _
  | @wd v hv => rw [F_path L hb ((based L hb).wd_r v hv)]; exact mul_inv_cancel _)

lemma ofH_cl {v : (comp L b).Cube} {w} (h : Reach (comp L b) (based L hb).b v w) :
    ofH L hb ((based L hb).cl w) = psi L w * (P L hb v)⁻¹ := F_path L hb h

lemma toH_ofH (h) : toH L hb (ofH L hb h) = h := by
  have : (toH L hb).comp (ofH L hb) = MonoidHom.id _ := (based L hb).ext fun c => by
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    unfold ofH
    rw [Based.lift_g]
    by_cases hc : ∃ i, (comp L b).col c = {i}
    · obtain ⟨i, hi⟩ := hc
      have mi : i ∈ (comp L b).col c := by rw [hi]; simp
      have e0 : ∀ ε, (comp L b).col ((comp L b).d ε i c) = ∅ := fun ε => by
        rw [(comp L b).col_d ε i c mi, hi]; simp
      have one : ∀ ε, toH L hb (P L hb ((comp L b).d ε i c)) = 1 := fun ε => by
        rw [P, toH_psi]; exact (based L hb).rel (.wd (e0 ε))
      rw [F_e L hb hi, map_mul, map_mul, map_inv, one, one, toH_psi, one_mul, inv_one, mul_one]; rfl
    · have h1 : F L hb c = 1 := dite_eq_right hc
      rw [h1, map_one]; exact ((based L hb).rel (.junk (not_exists.mp hc))).symm
  exact DFunLike.congr_fun this h

lemma ofH_mem (h) : ofH L hb h ∈ loops X b := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ h
  induction w using FreeGroup.induction_on with
  | one => rw [map_one, map_one]; exact one_mem _
  | of c =>
    show ofH L hb ((based L hb).g c) ∈ _
    unfold ofH
    rw [Based.lift_g]
    by_cases hc : ∃ i, (comp L b).col c = {i}
    · obtain ⟨i, hi⟩ := hc
      have mi : i ∈ (comp L b).col c := by rw [hi]; simp
      have e0 : ∀ ε, (comp L b).col ((comp L b).d ε i c) = ∅ := fun ε => by
        rw [(comp L b).col_d ε i c mi, hi]; simp
      rw [F_e L hb hi]
      have h1 := Reach.up hi ((based L hb).wd_r _ (e0 false))
      have h2 := reach_val L (h1.trans ((based L hb).wd_r _ (e0 true)).inv)
      refine ⟨_, h2, ?_⟩
      rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]; rfl
    · have h1 : F L hb c = 1 := dite_eq_right hc
      rw [h1]; exact one_mem _
  | inv_of c ih => rw [map_inv, map_inv]; exact inv_mem ih
  | mul x y hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy

/-- A path in `X` from `b`, as a path in the component. -/
lemma path_lift {v : X.Cube} {w} (h : Reach X b v w) : ∃ hv : Conn₀ L b v, ∃ w',
    Reach (comp L b) (based L hb).b ⟨v, hv⟩ w' ∧ psi L w' = PresentedGroup.mk _ w := by
  obtain ⟨hv, w', h1, h2⟩ := reach_lift L (based L hb).b.2 h
  exact ⟨hv, w', h1, by rw [← h2]; rfl⟩

/-- **The group `H` of `Based` is the group of classes of edge loops.** -/
noncomputable def loopEquiv : loops X b ≃* (based L hb).H where
  toFun g := toH L hb g.1
  invFun h := ⟨ofH L hb h, ofH_mem L hb h⟩
  left_inv := by
    rintro ⟨_, w, hw, rfl⟩
    apply Subtype.ext
    obtain ⟨hv, w', h1, h2⟩ := path_lift L hb hw
    show ofH L hb (toH L hb (PresentedGroup.mk _ w)) = PresentedGroup.mk _ w
    rw [← h2, toH_psi, ofH_cl L hb h1]
    have : (⟨b, hv⟩ : (comp L b).Cube) = (based L hb).b := rfl
    rw [this, P_b, inv_one, mul_one]
  right_inv h := toH_ofH L hb h
  map_mul' g g' := map_mul _ _ _

lemma height_psi (w) : height X (psi L (b := b) w) = Based.len w := by
  have : (height X).comp (psi L) = Based.len (X := comp L b) := by
    refine FreeGroup.ext_hom _ _ fun c => ?_
    rw [MonoidHom.comp_apply, psi_of]
    exact (PresentedGroup.toGroup.of _).trans (FreeGroup.lift_apply_of).symm
  exact DFunLike.congr_fun this w

/-- The height homomorphism along a path. -/
lemma phi_path {v : X.Cube} {w} (h : Reach X b v w) : ∃ hv : Conn₀ L b v,
    Multiplicative.toAdd ((based L hb).φ (toH L hb (PresentedGroup.mk _ w))) =
      Multiplicative.toAdd (height X (PresentedGroup.mk _ w)) - (based L hb).pot ⟨v, hv⟩ := by
  obtain ⟨hv, w', h1, h2⟩ := path_lift L hb h
  refine ⟨hv, ?_⟩
  rw [← h2, toH_psi, height_psi]; exact (based L hb).ph_path h1

lemma pot_b : (based L hb).pot (based L hb).b = 0 := by
  unfold Based.pot; rw [(based L hb).wd_b, map_one]; rfl

/-- **The height homomorphism is the signed length.** -/
lemma phi_loop (g : loops X b) : (based L hb).φ (loopEquiv L hb g) = height X g.1 := by
  obtain ⟨_, w, hw, rfl⟩ := g
  obtain ⟨hv, h⟩ := phi_path L hb hw
  have e : (⟨b, hv⟩ : (comp L b).Cube) = (based L hb).b := rfl
  rw [e, pot_b, sub_zero] at h
  exact Multiplicative.toAdd.injective h

/-- **The kernel `N` of `Based` is the group of loops of signed length zero.** -/
noncomputable def levelEquiv : levelLoops X b ≃* (based L hb).N where
  toFun g := ⟨loopEquiv L hb ⟨g.1, g.2.1⟩, by
    rw [MonoidHom.mem_ker, phi_loop]; exact g.2.2⟩
  invFun h := ⟨((loopEquiv L hb).symm h.1).1, ((loopEquiv L hb).symm h.1).2, by
    show height X _ = 1
    rw [← phi_loop L hb, MulEquiv.apply_symm_apply]; exact h.2⟩
  left_inv g := by
    apply Subtype.ext
    exact congrArg (fun z : loops X b => z.1) ((loopEquiv L hb).symm_apply_apply ⟨g.1, g.2.1⟩)
  right_inv h := by
    apply Subtype.ext
    exact (loopEquiv L hb).apply_symm_apply h.1
  map_mul' g g' := Subtype.ext (map_mul (loopEquiv L hb) ⟨g.1, g.2.1⟩ ⟨g'.1, g'.2.1⟩)

end Comp
end CdTwo
