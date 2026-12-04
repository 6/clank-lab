import HomParityBound
namespace HomPhysicalParity
open HomPhysicalSweep

theorem first_mem (rs:List (Fin 2→Fin n)) (r:Fin 2→Fin n) (hr:r∈rs) :
    first r∈coverRows rs := by
  simp only [coverRows,List.mem_flatMap,List.mem_reverse]
  exact ⟨r,hr,by simp⟩

theorem second_mem (rs:List (Fin 2→Fin n)) (r:Fin 2→Fin n) (hr:r∈rs) :
    second r∈coverRows rs := by
  simp only [coverRows,List.mem_flatMap,List.mem_reverse]
  exact ⟨r,hr,by simp⟩

theorem root_even (rs:List (Fin 2→Fin n)) (a:Fin n) :
    (result rs a)[(liftVertex a false).val]?=some true :=
  (result_reach rs a a false).mpr (.refl _)

theorem loop_both (rs:List (Fin 2→Fin n)) (a:Fin n)
    (r:Fin 2→Fin n) (hr:r∈rs) (h0:r 0=a) (h1:r 1=a) :
    (result rs a)[(liftVertex a true).val]?=some true := by
  apply (result_reach rs a a true).mpr
  simpa [first,h0,h1] using
    Undirected.row_reachable (coverRows rs) (first r) (first_mem rs r hr)

theorem cover_edge_origin (rs:List (Fin 2→Fin n)) (e:Fin 2→Fin (2*n))
    (he:e∈coverRows rs) :
    ∃r∈rs,e=first r ∨ e=second r := by
  simpa [coverRows,List.mem_flatMap,List.mem_reverse,eq_comm] using he

theorem liftVertex_injective (b:Bool) : Function.Injective (fun v:Fin n=>liftVertex v b) := by
  intro u v h
  apply Fin.ext
  have hv:=congrArg Fin.val h
  simp only [liftVertex_val] at hv
  omega

theorem liftVertex_eq_iff (u v:Fin n) (b c:Bool) :
    liftVertex u b=liftVertex v c ↔ u=v ∧ b=c := by
  cases b <;> cases c <;> simp [Fin.ext_iff,liftVertex] <;> omega

def rowAdj (rs:List (Fin 2→Fin n)) (u v:Fin n) : Prop :=
  ∃r∈rs,(r 0=u ∧ r 1=v) ∨ (r 1=u ∧ r 0=v)

theorem cover_adj_iff (rs:List (Fin 2→Fin n)) (u v:Fin n) (b c:Bool) :
    (Undirected.graph (coverRows rs)).Adj (liftVertex u b) (liftVertex v c) ↔
      b≠c ∧ rowAdj rs u v := by
  constructor
  · rintro ⟨_,e,he,h⟩
    obtain ⟨r,hr,he|he⟩:=cover_edge_origin rs e he
    · subst e
      rcases h with ⟨h0,h1⟩|⟨h0,h1⟩
      · simp only [first,ite_true,show (1:Fin 2)≠0 by decide,if_false] at h0 h1
        rw [liftVertex_eq_iff] at h0 h1
        exact ⟨by aesop, r,hr,Or.inl ⟨h0.1,h1.1⟩⟩
      · simp only [first,ite_true,show (1:Fin 2)≠0 by decide,if_false] at h0 h1
        rw [liftVertex_eq_iff] at h0 h1
        exact ⟨by aesop, r,hr,Or.inr ⟨h0.1,h1.1⟩⟩
    · subst e
      rcases h with ⟨h0,h1⟩|⟨h0,h1⟩
      · simp only [second,ite_true,show (1:Fin 2)≠0 by decide,if_false] at h0 h1
        rw [liftVertex_eq_iff] at h0 h1
        exact ⟨by aesop, r,hr,Or.inl ⟨h0.1,h1.1⟩⟩
      · simp only [second,ite_true,show (1:Fin 2)≠0 by decide,if_false] at h0 h1
        rw [liftVertex_eq_iff] at h0 h1
        exact ⟨by aesop, r,hr,Or.inr ⟨h0.1,h1.1⟩⟩
  · rintro ⟨hb,r,hr,h⟩
    have hne:liftVertex u b≠liftVertex v c := by
      intro h; exact hb (liftVertex_eq_iff u v b c |>.mp h).2
    refine ⟨hne,?_⟩
    cases b <;> cases c
    · exact False.elim (hb rfl)
    · rcases h with ⟨h0,h1⟩|⟨h0,h1⟩
      · exact ⟨first r,first_mem rs r hr,Or.inl (by simp [first,h0,h1])⟩
      · exact ⟨second r,second_mem rs r hr,Or.inr (by simp [second,h0,h1])⟩
    · rcases h with ⟨h0,h1⟩|⟨h0,h1⟩
      · exact ⟨second r,second_mem rs r hr,Or.inl (by simp [second,h0,h1])⟩
      · exact ⟨first r,first_mem rs r hr,Or.inr (by simp [first,h0,h1])⟩
    · exact False.elim (hb rfl)

theorem isolated_no_edge (rs:List (Fin 2→Fin n)) (a:Fin n)
    (ha:∀r∈rs,r 0≠a ∧ r 1≠a) :
    ∀v,¬(Undirected.graph (coverRows rs)).Adj (liftVertex a false) v := by
  intro v he
  rcases he with ⟨_,e,he,(h0|h1)⟩
  · obtain ⟨r,hr,h|h⟩:=cover_edge_origin rs e he
    · subst e
      have hh:liftVertex (r 0) false=liftVertex a false := by simpa [first] using h0.1
      exact (ha r hr).1 (liftVertex_injective false hh)
    · subst e
      have hh:=congrArg Fin.val h0.1
      simp [second,liftVertex] at hh
      omega
  · obtain ⟨r,hr,h|h⟩:=cover_edge_origin rs e he
    · subst e
      have hh:=congrArg Fin.val h1.1
      simp [first,liftVertex] at hh
      omega
    · subst e
      have hh:liftVertex (r 1) false=liftVertex a false := by simpa [second] using h1.1
      exact (ha r hr).2 (liftVertex_injective false hh)

theorem isolated_reach (rs:List (Fin 2→Fin n)) (a:Fin n)
    (ha:∀r∈rs,r 0≠a ∧ r 1≠a) (v:Fin (2*n)) :
    (Undirected.graph (coverRows rs)).Reachable (liftVertex a false) v ↔
      v=liftVertex a false := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil=>rfl
    | cons h _=>exact False.elim (isolated_no_edge rs a ha _ h)
  · rintro rfl; exact .refl _

theorem isolate_only_even (rs:List (Fin 2→Fin n)) (a:Fin n)
    (ha:∀r∈rs,r 0≠a ∧ r 1≠a) (v:Fin n) (b:Bool) :
    (result rs a)[(liftVertex v b).val]?=some true ↔ v=a ∧ b=false := by
  rw [result_reach,isolated_reach rs a ha]
  constructor
  · intro h
    have hv:=congrArg Fin.val h
    cases b with
    | false=>exact ⟨liftVertex_injective false h,rfl⟩
    | true=>simp [liftVertex] at hv; omega
  · rintro ⟨rfl,rfl⟩; rfl

@[simp] theorem result_empty_rows (a:Fin n) :
    result [] a=HomPhysicalSweep.bits (HomPhysicalSweep.rootBits (liftVertex a false)) := by
  have he:Undirected.sweep ([]:List (Fin 2→Fin (2*n)))=id := rfl
  simp [result,coverRows,he]

end HomPhysicalParity
#print axioms HomPhysicalParity.loop_both
#print axioms HomPhysicalParity.isolate_only_even
