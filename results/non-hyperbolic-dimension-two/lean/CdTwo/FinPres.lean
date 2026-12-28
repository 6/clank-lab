import CdTwo.Loops

/-!
A group acting freely, with finitely many orbits, on a connected and simply connected part of a
cube complex is finitely presented. Proved with no cited input.
-/

open Finset

namespace CdTwo

/-- A retract of a finitely presented group is finitely presented. -/
theorem finPres_of_retract {N Q : Type} [Group N] [Group Q] [hQ : Group.IsFinitelyPresented Q]
    (s : N →* Q) (r : Q →* N) (h : r.comp s = MonoidHom.id N) : Group.IsFinitelyPresented N := by
  have hrs : ∀ n, r (s n) = n := fun n => congrArg (fun f : N →* N => f n) h
  obtain ⟨m, φ, hφ, -⟩ := hQ.out
  let S : Set Q := Set.range fun i : Fin m => (φ (FreeGroup.of i))⁻¹ * s (r (φ (FreeGroup.of i)))
  refine Group.IsFinitelyPresented.of_surjective r (fun n => ⟨s n, hrs n⟩)
    ⟨S, Set.finite_range _, le_antisymm ?_ ?_⟩
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    show r _ = 1
    rw [map_mul, map_inv, hrs, inv_mul_cancel]
  · intro y hy
    have e : (QuotientGroup.mk' (Subgroup.normalClosure S)).comp ((s.comp r).comp φ) =
        (QuotientGroup.mk' (Subgroup.normalClosure S)).comp φ := by
      ext i
      have m : (φ (FreeGroup.of i))⁻¹ * s (r (φ (FreeGroup.of i))) ∈ Subgroup.normalClosure S :=
        Subgroup.subset_normalClosure ⟨i, rfl⟩
      exact (QuotientGroup.eq.mpr m).symm
    obtain ⟨w, rfl⟩ := hφ y
    have e' := congrArg (fun f => f w) e
    have hy : r (φ w) = 1 := hy
    simp only [MonoidHom.comp_apply, hy, map_one] at e'
    exact (QuotientGroup.eq_one_iff _).mp e'.symm

namespace CubeCx

variable {ι : Type} [LinearOrder ι] (X : CubeCx ι)

/-- An action by automorphisms preserving colours, faces and heights. -/
structure Acts (N : Type) [Group N] [MulAction N X.Cube] : Prop where
  col : ∀ (n : N) c, X.col (n • c) = X.col c
  d : ∀ (n : N) ε i c, i ∈ X.col c → X.d ε i (n • c) = n • X.d ε i c
  ht : ∀ (n : N) c, X.ht (n • c) = X.ht c
  free : ∀ (n : N) c, X.col c = ∅ → n • c = c → n = 1

/-- `P` is connected: a property of vertices preserved along the edges in `P` is constant. -/
def Conn (P : Set X.Cube) : Prop :=
  ∀ p : X.Cube → Prop,
    (∀ e ∈ P, ∀ i, X.col e = {i} → (p (X.d false i e) ↔ p (X.d true i e))) →
    ∀ v ∈ P, ∀ w ∈ P, X.col v = ∅ → X.col w = ∅ → p v → p w

variable {X}

lemma col_edge {e : X.Cube} {i : ι} (h : X.col e = {i}) (ε : Bool) : X.col (X.d ε i e) = ∅ := by
  rw [X.col_d ε i e (by simp [h]), h]; simp

theorem finPres_of_action [Finite ι] {N : Type} [Group N] [MulAction N X.Cube] (hN : X.Acts N)
    {P : Set X.Cube} (hinv : ∀ (n : N), ∀ c ∈ P, n • c ∈ P)
    (hface : ∀ c ∈ P, ∀ ε, ∀ i ∈ X.col c, X.d ε i c ∈ P)
    (hfin : (Quotient.mk (MulAction.orbitRel N X.Cube) '' P).Finite)
    (hne : ∃ v ∈ P, X.col v = ∅) (hc : X.Conn P) (hl : X.LoopFree P) :
    Group.IsFinitelyPresented N := by
  classical
  let O := Quotient (MulAction.orbitRel N X.Cube)
  let mk : X.Cube → O := Quotient.mk _
  have mk_smul : ∀ (n : N) c, mk (n • c) = mk c := fun n c =>
    Quotient.sound (MulAction.orbitRel_apply.mpr ⟨n, rfl⟩)
  have mk_out : ∀ c, ∃ n : N, n • (mk c).out = c := fun c => by
    obtain ⟨n, hn⟩ : ∃ n : N, n • c = (mk c).out := Quotient.exact (Quotient.out_eq (mk c))
    exact ⟨n⁻¹, by rw [← hn, inv_smul_smul]⟩
  have col_out : ∀ c, X.col (mk c).out = X.col c := fun c => by
    obtain ⟨n, hn⟩ := mk_out c
    have := hN.col n (mk c).out
    rw [hn] at this; exact this.symm
  -- generators: orbits of cubes in P
  let α : Type := ↥(mk '' P)
  have : Finite α := hfin
  let γ : X.Cube → FreeGroup α := fun e => if h : mk e ∈ mk '' P then FreeGroup.of ⟨mk e, h⟩ else 1
  have γ_smul : ∀ (n : N) e, γ (n • e) = γ e := fun n e => by simp only [γ, mk_smul]
  let rel : X.Cube → ι → ι → FreeGroup α := fun c i j =>
    γ (X.d false j c) * γ (X.d true i c) * (γ (X.d false i c) * γ (X.d true j c))⁻¹
  let R : Set (FreeGroup α) := {w | ∃ c ∈ P, ∃ i j, i ≠ j ∧ X.col c = {i, j} ∧ w = rel c i j}
  have hR : R.Finite := by
    refine (Set.finite_range fun z : α × ι × ι => rel z.1.1.out z.2.1 z.2.2).subset ?_
    rintro w ⟨c, hcP, i, j, hij, hcol, rfl⟩
    refine ⟨(⟨mk c, c, hcP, rfl⟩, i, j), ?_⟩
    obtain ⟨n, hn⟩ := mk_out c
    have col' : X.col (mk c).out = {i, j} := by rw [col_out, hcol]
    have hi : i ∈ X.col (mk c).out := by simp [col']
    have hj : j ∈ X.col (mk c).out := by simp [col']
    show rel (mk c).out i j = rel c i j
    conv_rhs => rw [← hn]
    simp only [rel, hN.d _ _ _ _ hi, hN.d _ _ _ _ hj, γ_smul]
  have : Finite R := hR
  let Q := PresentedGroup R
  let g : X.Cube → Q := fun e => PresentedGroup.mk R (γ e)
  have g_smul : ∀ (n : N) e, g (n • e) = g e := fun n e => by simp only [g, γ_smul]
  obtain ⟨p, hp⟩ := hl Q g (fun c hcP i j hij hcol => by
    have : PresentedGroup.mk R (rel c i j) = 1 :=
      PresentedGroup.one_of_mem ⟨c, hcP, i, j, hij, hcol, rfl⟩
    simp only [rel, map_mul, map_inv] at this
    exact mul_inv_eq_one.mp this)
  obtain ⟨v₀, hv₀, hv₀c⟩ := hne
  -- the homomorphism from N to the presented group
  have key : ∀ (n : N) v, v ∈ P → X.col v = ∅ →
      p (n • v) * (p v)⁻¹ = p (n • v₀) * (p v₀)⁻¹ := by
    intro n v hv hvc
    refine hc (fun w => p (n • w) * (p w)⁻¹ = p (n • v₀) * (p v₀)⁻¹) ?_ v₀ hv₀ v hv hv₀c hvc rfl
    intro e he i hi
    have mi : i ∈ X.col e := by simp [hi]
    have e1 := hp e he i hi
    have e2 := hp (n • e) (hinv n e he) i (by rw [hN.col, hi])
    rw [g_smul, hN.d _ _ _ _ mi, hN.d _ _ _ _ mi, e1] at e2
    have : p (n • X.d true i e) * (p (X.d true i e))⁻¹ =
        p (n • X.d false i e) * (p (X.d false i e))⁻¹ := by
      have e3 : p (n • X.d true i e) =
          p (n • X.d false i e) * ((p (X.d false i e))⁻¹ * p (X.d true i e)) := by
        rw [e2]; group
      rw [e3]; group
    rw [this]
  let θ : N →* Q :=
    { toFun := fun n => p (n • v₀) * (p v₀)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by
        have := key a (b • v₀) (hinv b _ hv₀) (by rw [hN.col, hv₀c])
        rw [← this, mul_smul]; group }
  -- positions of vertices in N
  choose ν hν using mk_out
  have ν_smul : ∀ (n : N) v, X.col v = ∅ → ν (n • v) = n * ν v := by
    intro n v hv
    have h1 : ν (n • v) • (mk v).out = n • v := by
      have := hν (n • v); rwa [mk_smul] at this
    have h2 : (n * ν v) • (mk v).out = n • v := by rw [mul_smul, hν]
    have h3 : ((n * ν v)⁻¹ * ν (n • v)) • (mk v).out = (mk v).out := by
      rw [mul_smul, h1, ← h2, inv_smul_smul]
    have h4 : X.col (mk v).out = ∅ := by rw [col_out, hv]
    exact (inv_mul_eq_one.mp (hN.free _ _ h4 h3)).symm
  let lam : X.Cube → N := fun e => if h : ∃ i, X.col e = {i} then
    (ν (X.d false h.choose e))⁻¹ * ν (X.d true h.choose e) else 1
  have hlam : ∀ e i, X.col e = {i} → lam e = (ν (X.d false i e))⁻¹ * ν (X.d true i e) := by
    intro e i hi
    have h : ∃ i, X.col e = {i} := ⟨i, hi⟩
    have : h.choose = i := by
      exact (singleton_injective (hi.symm.trans h.choose_spec)).symm
    simp only [lam, dite_eq_left h, this]
  have lam_smul : ∀ (n : N) e i, X.col e = {i} → lam (n • e) = lam e := by
    intro n e i hi
    have mi : i ∈ X.col e := by simp [hi]
    rw [hlam e i hi, hlam (n • e) i (by rw [hN.col, hi]), hN.d _ _ _ _ mi, hN.d _ _ _ _ mi,
      ν_smul _ _ (col_edge hi _), ν_smul _ _ (col_edge hi _)]
    group
  let φ : FreeGroup α →* N := FreeGroup.lift fun q => lam q.1.out
  have hφ : ∀ e ∈ P, ∀ i, X.col e = {i} → φ (γ e) = lam e := by
    intro e he i hi
    have h : mk e ∈ mk '' P := ⟨e, he, rfl⟩
    have h1 : γ e = FreeGroup.of ⟨mk e, h⟩ := dite_eq_left h
    rw [h1]
    show FreeGroup.lift _ _ = _
    rw [FreeGroup.lift_apply_of]
    have h2 : X.col (mk e).out = {i} := by rw [col_out, hi]
    show lam (mk e).out = lam e
    conv_rhs => rw [← hν e]
    exact (lam_smul _ _ i h2).symm
  let π : Q →* N := PresentedGroup.toGroup (f := fun q : α => lam q.1.out) (rels := R) (by
    rintro w ⟨c, hcP, i, j, hij, hcol, rfl⟩
    have mi : i ∈ X.col c := by simp [hcol]
    have mj : j ∈ X.col c := by simp [hcol]
    have ci := fun ε => (col_pair hij hcol ε).1
    have cj := fun ε => (col_pair hij hcol ε).2
    show φ (rel c i j) = 1
    simp only [rel, map_mul, map_inv]
    rw [hφ _ (hface c hcP _ j mj) i (cj _), hφ _ (hface c hcP _ i mi) j (ci _),
      hφ _ (hface c hcP _ i mi) j (ci _), hφ _ (hface c hcP _ j mj) i (cj _),
      hlam _ i (cj _), hlam _ j (ci _), hlam _ j (ci _), hlam _ i (cj _),
      X.d_comm false false i j c mi mj hij, X.d_comm true false i j c mi mj hij,
      X.d_comm false true i j c mi mj hij, X.d_comm true true i j c mi mj hij]
    group)
  have hπ : ∀ e ∈ P, ∀ i, X.col e = {i} → π (g e) = lam e := fun e he i hi => hφ e he i hi
  have pos : ∀ v ∈ P, X.col v = ∅ → π (p v) * (ν v)⁻¹ = π (p v₀) * (ν v₀)⁻¹ := by
    intro v hv hvc
    refine hc (fun w => π (p w) * (ν w)⁻¹ = π (p v₀) * (ν v₀)⁻¹) ?_ v₀ hv₀ v hv hv₀c hvc rfl
    intro e he i hi
    have e1 := hπ e he i hi
    rw [hp e he i hi, hlam e i hi, map_mul, map_inv] at e1
    have : π (p (X.d true i e)) * (ν (X.d true i e))⁻¹ =
        π (p (X.d false i e)) * (ν (X.d false i e))⁻¹ := by
      have e3 : π (p (X.d true i e)) = π (p (X.d false i e)) *
          ((ν (X.d false i e))⁻¹ * ν (X.d true i e)) := by rw [← e1]; group
      rw [e3]; group
    rw [this]
  set C := π (p v₀) * (ν v₀)⁻¹ with hC
  have hθ : ∀ n, π (θ n) = C * n * C⁻¹ := by
    intro n
    have h1 := pos (n • v₀) (hinv n _ hv₀) (by rw [hN.col, hv₀c])
    rw [ν_smul n v₀ hv₀c] at h1
    have h2 : π (p (n • v₀)) = C * (n * ν v₀) := by rw [← h1]; group
    show π (p (n • v₀) * (p v₀)⁻¹) = _
    rw [map_mul, map_inv, h2, hC]; group
  exact finPres_of_retract θ ((MulAut.conj C⁻¹).toMonoidHom.comp π) (by
    ext n
    show C⁻¹ * π (θ n) * C⁻¹⁻¹ = n
    rw [hθ]; group)

end CubeCx

end CdTwo
