import Joint
import Mathlib.Tactic.Group

/- The subgroup before the zero coordinates are filled.
   All multiplications put the path traversed first on the right. -/
namespace Marin.Paths
open Rigidity
noncomputable section
variable {H A G : Type} [Group H] [Group A] [Group G]

/-- Input from BMR §3, with one specified Artin element. No presentation of G required. -/
def SubgroupData (j : H →* A) (ψ : H →* G) (a b c : A) : Prop :=
  Function.Injective j ∧ Function.Surjective ψ ∧
  ∃ (k t u s : H),
    a*b*a*b = b*a*b*a ∧ a*c = c*a ∧ c*b*c = b*c*b ∧
    j k = a^3 ∧ j t = a*b*a⁻¹ ∧ j u = b ∧ j s = c ∧ ψ k = 1 ∧
    ∀ L : Subgroup H, k ∈ L → t ∈ L → u ∈ L → s ∈ L → ∀ x, x ∈ L

private def readWord (g : Fin 4 → G) (w : Word) :=
  (w.map fun p => if p.2 then g p.1 else (g p.1)⁻¹).prod

private lemma extend (g : Fin 4 → G)
    (br : ∀ i : Fin 4, i ≠ 0 → g 0 * g i * g 0 = g i * g 0 * g i)
    (vu : g 2 * g 1 = g 3 * g 2) (tv : g 2 * g 1 = g 1 * g 3) :
    ∃ q : Braid →* G, ∀ i, q (generators i) = g i := by
  have rel {x y} (h : Relator x y) : readWord g x = readWord g y := by
    cases h with
    | cancel i b => cases b <;> simp [readWord]
    | braid i hi => simpa [readWord,mul_assoc] using br i hi
    | eqVU => simpa [readWord] using vu
    | eqTV => simpa [readWord] using tv
  have ok {x y} (h : WordCongr x y) : readWord g x = readWord g y := by
    induction h with
    | rel h => exact rel h
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ i k => exact i.trans k
    | append _ _ i k => simp only [readWord,List.map_append,List.prod_append] at *; rw [i,k]
  let q : Braid →* G :=
    { toFun := Quotient.lift (readWord g) (fun _ _ h => ok h)
      map_one' := rfl
      map_mul' := by
        intro x y
        induction x using Quotient.inductionOn with
        | _ x =>
          induction y using Quotient.inductionOn with
          | _ y =>
            change readWord g (x ++ y) = readWord g x * readWord g y
            simp [readWord] }
  exact ⟨q,fun i => show readWord g [(i,true)] = g i by simp [readWord]⟩

private lemma conj_braid {a b c : A} (ac : a*c = c*a) (bc : c*b*c = b*c*b) :
    c*(a*b*a⁻¹)*c = (a*b*a⁻¹)*c*(a*b*a⁻¹) := by
  have f := congrArg (MulAut.conj a) bc
  rw [map_mul,map_mul,map_mul,map_mul,show MulAut.conj a c = c by
    rw [MulAut.conj_apply,ac,mul_inv_cancel_right]] at f
  exact f

/-- The new CP letter is u t u⁻¹. The other cyclic pair needs the filling. -/
theorem filling {j : H →* A} {ψ : H →* G} {a b : A} {s : H}
    (data : SubgroupData j ψ a b (j s)) :
    ∃ (t u : H), j t = a*b*a⁻¹ ∧ j u = b ∧
    ∃ q : Braid →* G, Function.Surjective q ∧ q (generators 0) = ψ s ∧
      q (generators 1) = ψ t ∧ q (generators 2) = ψ u ∧ q (generators 3) = ψ (u*t*u⁻¹) := by
  obtain ⟨inj,sur,k,t,u,s',ab,ac,bc,hk,ht,hu,hs,kill,gen⟩ := data
  have := inj hs
  subst s'
  let v := u*t*u⁻¹
  have hv : j v = a⁻¹*b*a := by
    dsimp [v]
    rw [map_mul,map_mul,map_inv,hu,ht]
    calc
      _ = a⁻¹*(a*b*a*b)*a⁻¹*b⁻¹ := by group
      _ = _ := by rw [ab]; group
  have tv : ψ u * ψ t = ψ t * ψ v := by
    have eq : u*t = t*(k*v*k⁻¹) := by
      apply inj
      simp only [map_mul,map_inv,hu,ht,hk,hv]
      calc
        _ = (b*a*b*a)*a⁻¹*a⁻¹ := by group
        _ = _ := by rw [← ab]; group
    simpa [kill] using congrArg ψ eq
  have braid (x : H) (h : j s * j x * j s = j x * j s * j x) :
      ψ s * ψ x * ψ s = ψ x * ψ s * ψ x := by
    simpa using congrArg ψ (inj (show j (s*x*s) = j (x*s*x) by simpa using h))
  let g : Fin 4 → G := ![ψ s,ψ t,ψ u,ψ v]
  have br (i : Fin 4) (hi : i ≠ 0) : g 0 * g i * g 0 = g i * g 0 * g i := by
    fin_cases i
    · exact (hi rfl).elim
    · exact braid t (by rw [ht]; exact conj_braid ac bc)
    · exact braid u (by rw [hu]; exact bc)
    · exact braid v (by rw [hv]; simpa using conj_braid (Commute.inv_left ac) bc)
  obtain ⟨q,hq⟩ := extend g br (show ψ u * ψ t = ψ v * ψ u by simp [v,mul_assoc]) tv
  refine ⟨t,u,ht,hu,q,?_,hq 0,hq 1,hq 2,hq 3⟩
  rintro y
  obtain ⟨x,rfl⟩ := sur y
  exact gen (q.range.comap ψ) (show ψ k ∈ q.range by rw [kill]; exact q.range.one_mem)
    ⟨_,hq 1⟩ ⟨_,hq 2⟩ ⟨_,hq 0⟩ x

#print axioms filling
end
end Marin.Paths
