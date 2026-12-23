import Hks.Final

/-! The main theorem for two-sided subshifts. -/

namespace HKS.Proof
open HKS

/-! ### Equal subshifts -/

theorem it_split' (f : Rule) (a b : ℕ) (l : X) : it f (b + a) l = (it f b l).flatMap (it f a) := by
  induction a generalizing l with
  | zero => simp [it]
  | succ a ih =>
    rw [← Nat.add_assoc, iterSucc, ih, List.flatMap_assoc]
    congr 1; funext l; rw [iterSucc]

theorem point_exists : ∃ x : ℤ → X, Pt s x := by
  obtain ⟨y, hy, -⟩ := sym_point_exists
  obtain ⟨x, κ, -, I⟩ := B1_imgExists _ _ e y 0 e_ne
  exact ⟨x, encPt hy I⟩

/-- Every legal word of `s` occurs in every point. -/
theorem occurs {x : ℤ → X} (hx : Pt s x) (w : W) (hw : legal s w) :
    ∃ c, seg x c w.length = w := by
  obtain ⟨y, κ, hy, I⟩ := B5_liftE x hx
  obtain ⟨n, l, r, t, hb⟩ := (A1_encode w).1 hw
  obtain ⟨c, hc⟩ := A2_everyWord y hy (it h n l) ⟨n, l, [], [], by simp⟩
  obtain ⟨-, w2⟩ := I.window c (it h n l).length
  rw [hc] at w2
  change seg x (κ c) (block n l).length = block n l at w2
  rw [hb] at w2
  refine ⟨κ c + r.length, ?_⟩
  rw [← seg_sub x (κ c) (r ++ w ++ t).length r.length w.length (by simp), w2]
  simp

/-- A nonerasing rule with the same two-sided subshift as `s` has the same legal words. -/
theorem language_of_subshift (f : Rule) (ne : Nonerasing f)
    (H : ∀ x : ℤ → X, Pt f x ↔ Pt s x) (w : W) : legal f w ↔ legal s w := by
  obtain ⟨x, hx⟩ := point_exists
  have occ := fun w hw => occurs hx w hw
  constructor
  · rintro ⟨n, l, r, t, e⟩
    -- the image of `x` under `f^n` is again a point of the subshift of `f`
    obtain ⟨x', κ', -, I'⟩ := B1_imgExists _ _ (it f n) x 0 (it_ne ne n)
    have hx' : Pt f x' := by
      intro c m
      obtain ⟨k, N, hi⟩ := cover (it_ne ne n) I' c m
      obtain ⟨m', l', r', t', e'⟩ := (H x).2 hx k N
      obtain ⟨g1, g2, hg⟩ := hi
      refine ⟨m' + n, l', r'.flatMap (it f n) ++ g1, g2 ++ t'.flatMap (it f n), ?_⟩
      rw [it_split', e', List.flatMap_append, List.flatMap_append, ← hg]; simp
    have single : legal s [l] := by
      cases l
      · exact ⟨0, .z, [], [], by decide⟩
      · exact ⟨0, .o, [], [], by decide⟩
      · exact ⟨0, .u, [], [], by decide⟩
      · exact ⟨0, .v, [], [], by decide⟩
      · exact ⟨0, .d, [], [], by decide⟩
    obtain ⟨c, hc⟩ := occ [l] single
    have hl : x c = l := by
      have := (seg_eq_list x c [l]).1 hc 0 (by simp)
      simpa using this
    have rd := I'.read c
    rw [hl] at rd
    have := (H x').1 hx' (κ' c) (it f n l).length
    rw [rd] at this
    exact legal_infix this ⟨r, t, e.symm⟩
  · intro hw
    obtain ⟨c, hc⟩ := occ w hw
    have := (H x).2 hx c w.length
    rwa [hc] at this

/-- No nonerasing rule in the extended class generates the two-sided subshift of `s`. -/
theorem no_subshift :
    ¬ ∃ f : Rule, Nonerasing f ∧ mirror f ∧ ∀ x : ℤ → X, Pt f x ↔ Pt s x := by
  rintro ⟨f, ne, hm, H⟩
  exact S2_generators ⟨f, ne, hm, language_of_subshift f ne H⟩

end HKS.Proof
