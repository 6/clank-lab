import RankBalance
import RankService
import RankArc

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

namespace World
variable {p : ℝ → Point G} {A B : G.Curves} (h : World p) (k : Physical p A B)
include h k

theorem best {z : ℝ} (hz : 0 ≤ z) (v : G.V) :
    G.Reaches A B (z/G.rate) v ((p z).L v) ∧
    ∀ t, G.Reaches A B (z/G.rate) v t → (p z).L v ≤ t := by
  constructor
  · induction (h.all.valid z hz).via v with
    | start =>
      rw [(h.all.valid z hz).src]
      exact .start
    | @step e _ fits ih =>
      unfold Active at fits
      rw [← max_eq_left fits, ← h.label k e hz]
      exact .step ih
  intro t path
  induction path with
  | start => exact (h.all.valid z hz).src.le
  | @step e t _ ih =>
    calc
      (p z).L (G.head e) ≤ G.exitAt A B e ((p z).L (G.tail e)) := by
        rw [h.label k e hz]; exact le_max_left _ _
      _ ≤ G.exitAt A B e t := fifo (h.service k) e (h.nn hz _) ih

theorem inactive {z : ℝ} (hz : 0 ≤ z) (e : G.E)
    (he : (p z).L (G.head e) < G.exitAt A B e ((p z).L (G.tail e))) :
    ∃ r, r < (p z).L (G.tail e) ∧
      ∀ s, r ≤ s → s ≤ (p z).L (G.tail e) → A e s = A e ((p z).L (G.tail e)) := by
  rw [h.label k e hz] at he
  refine ⟨(p z).L (G.head e) - G.delay e,
    sub_lt_iff_lt_add.mpr ((lt_max_iff.mp he).resolve_left (lt_irrefl _)), ?_⟩
  intro s hs ht
  refine le_antisymm ((k.inArc e).mono ht) ?_
  rw [(k.inArc e).rank z hz, ← (k.outArc e).rank z hz]
  exact ((k.outArc e).mono (sub_le_iff_le_add.mp hs)).trans (h.order k e s)

end World

theorem realize (G : Network) (p : ℝ → Point G) (hi : Initial p) (hp : Piece p (Ici 0)) :
    G.Persistent := by
  have h : World p := ⟨hi, hp⟩
  obtain ⟨A, B, k⟩ := h.physical
  refine ⟨A, B, fun v z => (p z).L v, h.service k, h.supply k, h.demand k, ?_, ?_⟩
  · exact fun v => ⟨hp.cont v, fun _ ha _ _ hab => (h.mono ha hab).mono v⟩
  intro z hz
  exact ⟨(hp.valid z hz).src, fun h' => hi.dst z ⟨hz, h'⟩, h.best k hz,
    fun e => ⟨((k.inArc e).rank z hz).trans ((k.outArc e).rank z hz).symm,
      h.inactive k hz e⟩⟩

end
end Traffic.Forever

#print axioms Traffic.Forever.World.best
#print axioms Traffic.Forever.World.inactive
#print axioms Traffic.Forever.realize
