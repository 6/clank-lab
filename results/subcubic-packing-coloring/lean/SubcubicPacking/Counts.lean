-- The number of owners of each type is a row of the table, and every row is refuted.
import SubcubicPacking.Named
import SubcubicPacking.Rows
import SubcubicPacking.RecordsAll

namespace SubcubicPacking.Search

theorem Refuted.sound {W : World} {M : Mates W} (K : Colors M) {s : St} (h : Refuted W.n M.m s) : ∀ φ, Ready K s φ → False := by
  induction h with
  | mk D c _ hc ih => exact check_sound patterns_good ih c _ hc _ List.mem_cons_self

end SubcubicPacking.Search

namespace SubcubicPacking.Crit
open Classical Exchange Exchange.Graph Deficits
open Search (Ty)
set_option linter.all false
set_option autoImplicit false
variable {V : Type}
variable {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (H : Exact G i K)
include H

def Is (t : Ty) (w : V) : Prop := ∃ h : Site G i K w, ty H ⟨w,h⟩ = t

theorem num_count (t : Ty) : (num H t : Int) = count G (Is H t) := by
  have a := length_filter G.vs (Is H t)
  have b : S G.vs (fun x => bit (Is H t x)) = count G (Is H t) := rfl
  rw [← b,← a]
  have p : (((sites_ H).filter fun s => decide (ty H s = t)).map Subtype.val).Perm (G.vs.filter fun x => decide (Is H t x)) := by
    refine (List.perm_ext_iff_of_nodup (List.Nodup.map Subtype.val_injective ((sites_nd H).filter _)) (H.nd.filter _)).mpr fun x => ?_
    rw [List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨s,m,rfl⟩
      exact ⟨inVs G _,decide_eq_true ⟨s.2,of_decide_eq_true (List.mem_filter.mp m).2⟩⟩
    · rintro ⟨_,m⟩
      obtain ⟨h,e⟩ := of_decide_eq_true m
      exact ⟨⟨x,h⟩,List.mem_filter.mpr ⟨sites_mem H _,decide_eq_true e⟩,rfl⟩
  have := p.length_eq
  rw [List.length_map] at this
  exact_mod_cast this

theorem outer {w : V} (iw : i w = 1) (n : ¬ Site G i K w) (P : V → Prop) (hP : ∀ x, P x → K x) : G.N (ind P) w = 0 := by
  obtain ⟨a,b,c,t⟩ := H.geo.three w
  rw [t.eval,ind_false fun p => n (site iw t.xa (hP _ p)),ind_false fun p => n (site iw t.xb (hP _ p)),
    ind_false fun p => n (site iw t.xc (hP _ p))]
  rfl

theorem at_ (P : V → Prop) (hP : ∀ x, P x → K x) (t : Ty)
    (h : ∀ s : Own H, G.N (ind P) s.1 = if ty H s = t then 1 else 0) (w : V) : i w * G.N (ind P) w = ind (Is H t) w := by
  rcases flags H.val w with iw|iw
  · rw [iw,ind_false]
    · omega
    · rintro ⟨q,_⟩; have := q.1; omega
  · rw [iw,Int.one_mul]
    by_cases q : Site G i K w
    · rw [h ⟨w,q⟩]
      by_cases e : ty H ⟨w,q⟩ = t
      · rw [if_pos e,ind_true ⟨q,e⟩]
      · rw [if_neg e,ind_false fun ⟨_,e'⟩ => e e']
    · rw [outer H iw q P hP,ind_false fun ⟨q',_⟩ => q q']

theorem same_ {P Q : V → Prop} (h : ∀ x, P x ↔ Q x) : count G P = count G Q := by
  have : P = Q := funext fun x => propext (h x)
  rw [this]

/-- The owners of each type, counted. -/
theorem nums : (num H .T : Int) = count G (tight G i K) ∧ (num H .L : Int) = count G (loose G i K) ∧ (num H .X : Int) = count G (XC G i K) ∧
    (num H .A : Int) = count G (tA G i K) ∧ (num H .B : Int) = count G (tB G i K) ∧ (num H .C : Int) = count G (tC G i K) ∧
    (num H .F : Int) = count G (tF G i K) := by
  have ws := H.whiteSums
  have kE : ∀ x, EC G i K x → K x := fun _ e => e.1
  have kZ : ∀ x, ZC G i K x → K x := fun _ e => e.1
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [num_count]
  · rw [← ws.2.2.2.1]; unfold count; congr 1; funext w
    exact (at_ H _ (fun x q => q.1.1.1) _ (fun s => (sums H s).2.2.1) w).symm
  · rw [← ws.2.2.2.2]; unfold count; congr 1; funext w
    exact (at_ H _ (fun x q => q.1.1.1) _ (fun s => (sums H s).2.2.2.1) w).symm
  · rw [← ws.2.2.1]; unfold count; congr 1; funext w
    exact (at_ H _ (fun x q => q.1.1) _ (fun s => (sums H s).2.2.2.2) w).symm
  · refine same_ H fun w => ⟨?_,?_⟩
    · rintro ⟨q,e⟩
      have s := sums H ⟨w,q⟩
      rw [e] at s
      exact ⟨q.1,s.1,s.2.1⟩
    · rintro ⟨iw,a,b⟩
      by_cases q : Site G i K w
      · refine ⟨q,?_⟩
        have s := sums H ⟨w,q⟩
        have s1 := s.1.symm.trans a; have s2 := s.2.1.symm.trans b
        revert s1 s2
        generalize ty H ⟨w,q⟩ = y
        cases y <;> simp [Ty.e,Ty.z]
      · rw [outer H iw q _ kZ] at b; omega
  · refine same_ H fun w => ⟨?_,?_⟩
    · rintro ⟨q,e⟩
      have s := sums H ⟨w,q⟩
      rw [e] at s
      exact ⟨q.1,s.1,s.2.1⟩
    · rintro ⟨iw,a,b⟩
      by_cases q : Site G i K w
      · refine ⟨q,?_⟩
        have s := sums H ⟨w,q⟩
        have s1 := s.1.symm.trans a; have s2 := s.2.1.symm.trans b
        revert s1 s2
        generalize ty H ⟨w,q⟩ = y
        cases y <;> simp [Ty.e,Ty.z]
      · rw [outer H iw q _ kZ] at b; omega
  · refine same_ H fun w => ⟨?_,?_⟩
    · rintro ⟨q,e⟩
      have s := sums H ⟨w,q⟩
      rw [e] at s
      exact ⟨q.1,s.2.1⟩
    · rintro ⟨iw,b⟩
      by_cases q : Site G i K w
      · refine ⟨q,?_⟩
        have s := sums H ⟨w,q⟩
        have s2 := s.2.1.symm.trans b
        revert s2
        generalize ty H ⟨w,q⟩ = y
        cases y <;> simp [Ty.e,Ty.z]
      · rw [outer H iw q _ kZ] at b; omega
  · refine same_ H fun w => ⟨?_,?_⟩
    · rintro ⟨q,e⟩
      have s := sums H ⟨w,q⟩
      rw [e] at s
      exact ⟨q.1,s.1⟩
    · rintro ⟨iw,b⟩
      by_cases q : Site G i K w
      · refine ⟨q,?_⟩
        have s := sums H ⟨w,q⟩
        have s2 := s.1.symm.trans b
        revert s2
        generalize ty H ⟨w,q⟩ = y
        cases y <;> simp [Ty.e,Ty.z]
      · rw [outer H iw q _ kE] at b; omega

end SubcubicPacking.Crit

namespace SubcubicPacking.Crit
open Classical Exchange Exchange.Graph Deficits
open Search (Ty)
variable {V : Type} {G : Exchange.Graph V} {i : V → Int} {K : V → Prop}

/-- No optimal white set leaves a critical set that is dense enough and has at least nine vertices. -/
theorem none (h : Crit G i K) (nd : G.vs.Nodup) (n9 : 9 ≤ count G K) (dn : 5 * d G K ≤ 2 * count G K + 8) : False := by
  obtain ⟨m,r,_,de,e,t,l,x,z,A,B,C,mem,ee,et,el,ex,ez,eA,eB,eC⟩ := h.row n9 dn
  let H : Exact G i K := ⟨h,m,r,de,nd⟩
  have ns := nums H
  have sl := h.exactSlots m r
  have ne : Nonempty (Own H) := by
    by_contra q
    have : ∀ y, ¬ K y := by
      intro y k
      obtain ⟨w,iw,wy⟩ := whiteExists h.core k
      exact q ⟨⟨w,site iw wy k⟩⟩
    have z0 : count G K = 0 := by
      have : K = fun _ => False := funext fun y => eq_false (this y)
      rw [this]; unfold count ind bit; simpa using zeroS G.vs
    omega
  have n : num H = Search.types [e,t,l,x,z,A,B,C] := by
    funext y
    cases y <;> simp only [Search.types,List.getD_cons_zero,List.getD_cons_succ] <;> omega
  have em : (mates H).m = e := by
    have q := length_filter G.vs (EC G i K)
    have : S G.vs (fun x => bit (EC G i K x)) = count G (EC G i K) := rfl
    rw [this,ee] at q
    change (G.vs.filter fun x => decide (EC G i K x)).length = e
    exact_mod_cast q
  obtain ⟨D,h1,h2⟩ := Search.rows_refuted _ mem
  refine refute H ne (by rw [n]; exact h1) fun d m => ?_
  have q := h2 d m
  rw [← n] at q
  change Search.Refuted _ e d at q
  rw [← em] at q
  exact Search.Refuted.sound (named H) q

end SubcubicPacking.Crit
