import Sources

/- Presentation algebra and the normalized ninth root. -/
namespace Marin.Rigidity
open Module Slot
open Explicit (Ix Mat exponential)
noncomputable section

variable {G F K : Type} [Group G] [Field F] [CharZero F] [Field K]

theorem central {g : Fin 4 → G} (h : Laws g) :
    Commute (delta g) (g 0) ∧ ∀ j, Commute (delta g) (word g j) := by
  let S := g 0
  let T (i : Fin 3) := g i.succ
  let C := S * D g * S
  have br (i) : S * T i * S = T i * S * T i := h.braid i
  have pa (i) : T i * T (i-1) = D g := h.pair i
  have shift (i) : C * T (i-1) = T i * C := by
    unfold C
    rw [← pa i]
    simp only [mul_assoc]
    rw [← mul_assoc (T (i-1)) S, ← br, mul_assoc S (T (i-1)), ← mul_assoc (T i) S,
        ← mul_assoc S, ← mul_assoc S (T i), br i]
    simp only [mul_assoc]
  have back (i) : D g * T i = T (i-1) * D g := by
    calc
      _ = (T (i-1) * T (i-1-1)) * T i := by rw [pa]
      _ = _ := by
        have eq : ∀ i : Fin 3, i-1-1-1 = i := by decide
        rw [mul_assoc, ← pa (i-1-1), eq]
  have cd : C * D g = D g * C := by
    change C * (T 1 * T 0) = _
    rw [← mul_assoc, show C * T 1 = T 2 * C from shift 2, mul_assoc,
        show C * T 0 = T 1 * C from shift 1, ← mul_assoc, show T 2 * T 1 = D g from pa 2]
  have eq : delta g = D g * C := by simp [delta, C, S, mul_assoc]
  have ds : Commute (delta g) S := by
    change delta g * S = S * delta g
    rw [eq]
    exact congrArg (· * S) cd.symm |>.trans (by simp [C, mul_assoc])
  have dt (i) : Commute (delta g) (T i) := by
    change delta g * T i = T i * delta g
    have step : ∀ i : Fin 3, i+1-1 = i := by decide
    rw [eq, mul_assoc, show C * T i = T (i+1) * C by simpa [step] using shift (i+1),
        ← mul_assoc, back, step, mul_assoc]
  have dd : Commute (delta g) (D g) := (dt 1).mul_right (dt 0)
  refine ⟨ds, ?_⟩
  rintro (_|i|i|_|_)
  · exact Commute.one_right _
  · exact dt i
  · exact ds.mul_right (dt i)
  · exact dd
  · exact dd.inv_right

lemma normalized (x : PowerSeries F) (hx : PowerSeries.constantCoeff F x = 1)
    (hn : x^9 = 1) : x = 1 := by
  have e := geom_sum_mul x 9
  rw [hn, sub_self] at e
  refine sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ?_)
  intro bad
  have eq := congrArg (PowerSeries.constantCoeff F) bad
  simp [map_sum, hx] at eq

#print axioms central
#print axioms normalized
end
end Marin.Rigidity
