import LewisFitting.Product
import LewisFitting.Tower

/- Two universal vertices allow every Fitting height with the same prime graph. -/
namespace Lewis

theorem realize (G : Type) [Group G] [Finite G] [Group.IsSolvable G] {p q : ℕ}
    (up : universal G p) (uq : universal G q) (ne : p ≠ q) (n : ℕ) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (_ : Group.IsSolvable H),
      (∀ r, vertex H r ↔ vertex G r) ∧
      (∀ r s, r.Prime → s.Prime → r ≠ s → (edge H r s ↔ edge G r s)) ∧ ¬ heightLE n H := by
  obtain ⟨T,_,_,_,hT,big,_⟩ := tower n up.1.1 uq.1.1 ne
  refine ⟨G × T,inferInstance,inferInstance,inferInstance,productVertex up uq hT,
    fun r s pr ps rs => productEdge up uq hT pr ps rs,fun h => big ?_⟩
  exact heightLE_of_surjective n (MonoidHom.snd G T) (fun t => ⟨(1,t),rfl⟩) h

end Lewis
