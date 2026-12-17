import Converse
import Spenko

namespace Width.GenericModel
open Moments Spenko
noncomputable section

variable {n : ℕ}

def value (n : ℕ) (p : Poly ℂ) : genericRing n := ⟨_, gen_mem n p⟩

theorem center_value (p : Poly ℂ) :
    value n p ∈ Set.center (genericRing n) ↔ ∃ c : R n, gen n p = scalar c := by
  rw [center_iff_points, mem_center_gm_iff, gen_scalar_iff]
  have e (x : ℕ → Challenge.MatrixN n) :
      (pointEquiv n (value n p) : GM n) x = Matrix.of (eval x p) := points_gen x p
  have sc (c : ℂ) : c • (1 : Challenge.MatrixN n) = Matrix.of (scalar c) := by
    ext i j
    by_cases h : i = j <;> simp [scalar, Width.diag, h]
  simp only [e,sc,Equiv.apply_eq_iff_eq]
  rfl

theorem tr_map {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    (A B : Matrix (Fin n) (Fin n) S) :
    f.mapMatrix (A.trace • B) = (f.mapMatrix A).trace • f.mapMatrix B := by
  ext i j
  change f (A.trace * B i j) = (A.map f).trace * f (B i j)
  rw [map_mul, AddMonoidHom.map_trace]

theorem trace_fraction (I : Spenko.Inputs n) (hn : 2 ≤ n) (a : genericRing n) :
    ∃ u z : genericRing n, z ∈ Set.center (genericRing n) ∧ z ≠ 0 ∧
      u.val = a.val.trace • z.val := by
  obtain ⟨p,hp⟩ := mem_gen a.property
  obtain ⟨ms, num, hs, hnum⟩ := I.prop2_1 hn
  let i : Fin n := ⟨0, by omega⟩
  let s := multilinearPoly ms
  let u := substLast 0 (arity n) p (num i)
  refine ⟨value n u,value n s,?_,?_,?_⟩
  · rw [center_iff_points,mem_center_gm_iff]
    intro x
    change ∃ c : ℂ, points n (Matrix.of (gen n s)) x = _
    rw [points_gen]
    exact hs.1 x
  · obtain ⟨x,hx⟩ := hs.2
    intro he
    apply hx
    change Matrix.of (eval x s) = _
    refine (points_gen (n := n) x s).symm.trans ?_
    change points n (value n s).val x = _
    rw [he]
    exact congrFun (map_zero (points n)) x
  · apply points_injective
    funext x
    let f : R n →+* ℂ := (MvPolynomial.aeval (pt x)).toRingHom
    have ef (B : MatR n) : points n B x = f.mapMatrix B := rfl
    change points n (Matrix.of (gen n u)) x =
      points n (a.val.trace • Matrix.of (gen n s)) x
    rw [points_gen, hp, ef, tr_map, ← ef, ← ef, points_gen, points_gen]
    let w : Subst ℂ n := x
    let y : Subst ℂ n := fun k => w (0+k)
    let z := Function.update y (arity n) (eval w p)
    have eqS : ev z s = ev w s := by
      apply ev_congr (multilinearPoly_varsLt ms)
      intro k hk
      change Function.update y (arity n) (eval w p) k = w k
      rw [Function.update_of_ne (Nat.ne_of_lt hk)]
      simp [y]
    have eqA : ev z (.var (arity n)) = ev w p := by
      change Matrix.of (z (arity n)) = Matrix.of (eval w p)
      simp only [z, Function.update_self]
    change ev w (substLast 0 (arity n) p (num i)) = (ev w p).trace • ev w s
    rw [ev_substLast, (hnum i).2.2 z, eqA, eqS]
    change (ev w p ^ 1).trace • ev w s = _
    rw [pow_one]
end
end Width.GenericModel
