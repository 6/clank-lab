import MannCounts.Statement

/-! # From isomorphism classes to normal subgroups of the free group -/

namespace Mann

/-- Normal subgroups of index `n` in the free group on `d` letters. -/
def NormalOfIndex (n d : ℕ) : Type :=
  {W : Subgroup (FreeGroup (Fin d)) // W.Normal ∧ W.index = n}

/-- The number of normal subgroups of index `n` in the free group on `d` letters. -/
noncomputable def numNormal (n d : ℕ) : ℕ := Nat.card (NormalOfIndex n d)

variable {n d : ℕ}

instance : Finite (GenGroup n d) := by
  have : Finite (Group (Fin n)) :=
    Finite.of_injective (fun G : Group (Fin n) => fun a b => G.mul a b) (by
      intro G H h
      apply Group.ext
      funext a b
      exact congrFun (congrFun h a) b)
  unfold GenGroup
  infer_instance

instance : Finite (Quotient (isoSetoid n d)) := Quotient.finite _

section general
/-! These lemmas are for abstract types, so that no other structure of `Fin n` interferes. -/
variable {ι α β : Type} [Group α] [Group β]

theorem ker_lift_equiv (e : α ≃* β) (g : ι → α) :
    (FreeGroup.lift fun i => e (g i)).ker = (FreeGroup.lift g).ker := by
  have : FreeGroup.lift (fun i => e (g i)) = e.toMonoidHom.comp (FreeGroup.lift g) := by
    ext i; simp
  rw [this]
  ext x
  simp [MonoidHom.mem_ker]

theorem equiv_of_ker_eq (a : ι → α) (b : ι → β) (ha : Subgroup.closure (Set.range a) = ⊤)
    (hb : Subgroup.closure (Set.range b) = ⊤)
    (h : (FreeGroup.lift a).ker = (FreeGroup.lift b).ker) : Nonempty (α ≃* β) :=
  ⟨(QuotientGroup.quotientKerEquivOfSurjective _
      (FreeGroup.lift_surjective_iff_closure_range_eq_top.2 ha)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans
      (QuotientGroup.quotientKerEquivOfSurjective _
        (FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hb)))⟩

theorem index_ker_lift (a : ι → α) (ha : Subgroup.closure (Set.range a) = ⊤) :
    (FreeGroup.lift a).ker.index = Nat.card α := by
  rw [Subgroup.index_ker,
    MonoidHom.range_eq_top.2 (FreeGroup.lift_surjective_iff_closure_range_eq_top.2 ha)]
  simp

omit [Group α] in
theorem exists_transport (W : Subgroup (FreeGroup ι)) [W.Normal] (e : α ≃ (FreeGroup ι ⧸ W)) :
    ∃ (G : Group α) (g : ι → α), Subgroup.closure (Set.range g) = ⊤ ∧
      (FreeGroup.lift g).ker = W := by
  let G : Group α := e.group
  let φ : FreeGroup ι →* α := (e.mulEquiv.symm.toMonoidHom).comp (QuotientGroup.mk' W)
  have hφ : FreeGroup.lift (fun i => φ (FreeGroup.of i)) = φ := by
    ext i; simp
  have hs : Function.Surjective φ :=
    e.mulEquiv.symm.surjective.comp (QuotientGroup.mk'_surjective W)
  refine ⟨G, fun i => φ (FreeGroup.of i), ?_, ?_⟩
  · rw [← FreeGroup.lift_surjective_iff_closure_range_eq_top, hφ]
    exact hs
  · rw [hφ]
    ext x
    simp [φ, MonoidHom.mem_ker]

end general

/-- The kernel of the map from the free group given by a tuple in a group structure. -/
def kerOf (G : Group (Fin n)) (g : Fin d → Fin n) : Subgroup (FreeGroup (Fin d)) :=
  @MonoidHom.ker _ _ _ G.toMulOneClass (@FreeGroup.lift (Fin d) (Fin n) G g)

/-- Every normal subgroup of index `n` is the kernel of a surjection onto a structure. -/
theorem exists_struct (hn : 0 < n) (W : NormalOfIndex n d) :
    ∃ (G : GenGroup n d) (g : Fin d → Fin n), kerOf G.1 g = W.1 := by
  obtain ⟨W, hW, hi⟩ := W
  have hc : Nat.card (FreeGroup (Fin d) ⧸ W) = n := hi
  have : Finite (FreeGroup (Fin d) ⧸ W) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨G, g, h1, h2⟩ := exists_transport W (Finite.equivFinOfCardEq hc).symm
  exact ⟨⟨G, g, h1⟩, g, h2⟩

theorem exists_rep (hn : 0 < n) (W : NormalOfIndex n d) :
    ∃ x : Quotient (isoSetoid n d) × (Fin d → Fin n), kerOf x.1.out.1 x.2 = W.1 := by
  obtain ⟨G, g, h⟩ := exists_struct hn W
  obtain ⟨e⟩ : Nonempty (@MulEquiv (Fin n) (Fin n) G.1.toMul
      (Quotient.mk (isoSetoid n d) G).out.1.toMul) :=
    (isoSetoid n d).symm (Quotient.mk_out (s := isoSetoid n d) G)
  refine ⟨(Quotient.mk (isoSetoid n d) G, fun i => e (g i)), ?_⟩
  rw [← h]
  exact @ker_lift_equiv _ _ _ G.1 (Quotient.mk (isoSetoid n d) G).out.1 e g

instance finite_normalOfIndex [NeZero n] : Finite (NormalOfIndex n d) := by
  choose x hx using exists_rep (d := d) (Nat.pos_of_ne_zero (NeZero.ne n))
  exact Finite.of_injective x fun W W' h => Subtype.ext (by rw [← hx, ← hx, h])

theorem numNormal_le (hn : 0 < n) : numNormal n d ≤ numGroups n d * n ^ d := by
  choose x hx using exists_rep (d := d) hn
  have := Nat.card_le_card_of_injective x fun W W' h => Subtype.ext (by rw [← hx, ← hx, h])
  simpa [Nat.card_prod, Nat.card_fun, numNormal, numGroups] using this

theorem numGroups_le (hn : 0 < n) : numGroups n d ≤ numNormal n d := by
  have : NeZero n := ⟨by omega⟩
  have hex : ∀ G : GenGroup n d, ∃ (W : NormalOfIndex n d) (g : Fin d → Fin n),
      W.1 = kerOf G.1 g ∧ @Subgroup.closure (Fin n) G.1 (Set.range g) = ⊤ := by
    rintro ⟨G, g, hg⟩
    refine ⟨⟨kerOf G g, @MonoidHom.normal_ker _ _ _ G.toMulOneClass _, ?_⟩, g, rfl, hg⟩
    exact (@index_ker_lift _ _ G g hg).trans (by simp)
  choose W g hW hg using hex
  refine Nat.card_le_card_of_injective (fun q : Quotient (isoSetoid n d) => W q.out) ?_
  intro q q' h
  dsimp only at h
  rw [← Quotient.out_eq q, ← Quotient.out_eq q']
  apply Quotient.sound
  exact @equiv_of_ker_eq _ _ _ q.out.1 q'.out.1 _ _ (hg q.out) (hg q'.out)
    ((hW q.out).symm.trans ((congrArg Subtype.val h).trans (hW q'.out)))

end Mann
