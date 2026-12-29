import Toronto.Paths
import Toronto.JumpPath

/-! A jump using the deleted level can be replaced up to the first
ordinary edge reaching that level. This also detects a tag reaching
an extreme even when the original lift did not visit it. -/

namespace Toronto.Tree
variable {V : Type} {T : Tree V} {p q : Pt T} {l h a b : ℤ}

private theorem reflect_chain {A B : Set V} (e : T.flip.Chain (-h) (-l) A B) :
    T.Chain l h A B := by
  have inside {C : Set V} (w : T.flip.Inside (-h) (-l) C) : T.Inside l h C := by
    intro x hx
    have u := w hx
    change -h ≤ -T.z x ∧ -T.z x ≤ -l at u
    unfold InBand
    omega
  have good {C : Set V} (w : T.flip.Good C) : T.Good C := by
    obtain ⟨g,n,i,z⟩ := w
    refine ⟨g,n,-i,fun x hx => ?_⟩
    have d := z hx
    change -T.z x = i at d
    omega
  induction e with
  | refl g i => exact .refl (good g) (inside i)
  | step _ g i s ih =>
    refine .step ih (good g) (inside i) ⟨?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,f⟩ := s.1 hx
      exact ⟨y,hy,Or.symm f⟩
    · intro y hy
      obtain ⟨x,hx,f⟩ := s.2 hy
      exact ⟨x,hx,Or.symm f⟩

theorem Jump.toBottom [Finite V] (j : Jump a b p q) (hp : p.z = b) :
    ∃ B, T.AtLevel B a ∧ T.Chain a b p.A B := by
  have good : T.flip.Good p.A := by
    refine ⟨p.good.1,p.good.2.1,-b,fun x hx => ?_⟩
    exact congrArg Neg.neg ((p.level hx).trans hp)
  have level : T.flip.AtLevel p.A (-b) := fun _ hx =>
    congrArg Neg.neg ((p.level hx).trans hp)
  obtain ⟨B,az,c⟩ := T.flip.jump_path (h := -a) (by have := j.pos; omega) good level
    (by
      intro x hx
      obtain ⟨y,e,z⟩ := (j.span x hx).1
      exact ⟨y,by simpa [conn_flip] using e,congrArg Neg.neg z⟩)
    (by
      obtain ⟨x,hx,y,hy,n⟩ := j.multi
      exact ⟨x,hx,y,hy,by simpa [conn_flip] using n⟩)
  refine ⟨B,fun x hx => ?_, reflect_chain c⟩
  have z := az hx
  change -T.z x = -a at z
  omega

theorem Jump.toTop [Finite V] (j : Jump a b p q) (hp : p.z = a) :
    ∃ B, T.AtLevel B b ∧ T.Chain a b p.A B :=
  T.jump_path j.pos p.good (fun _ hx => (p.level hx).trans hp)
    (fun x hx => (j.span x hx).2) j.multi

private theorem first_exit {A B : Set V} {c : ℤ} (e : T.Chain a b A B)
    (cut : ∀ x, T.InBand a b x → T.InBand l h x ∨ T.z x = c)
    (start : ∃ u : Pt T, u.A = A ∧ Path l h p u) :
    (∃ u : Pt T, u.A = B ∧ Path l h p u) ∨
    ∃ u v, Path l h p u ∧ Ordinary u v ∧ v.z = c := by
  induction e with
  | refl => exact .inl start
  | @step _ C _ g ins sd ih =>
    rcases ih with ⟨u,rfl,w⟩|done
    · obtain ⟨x,hx,ux⟩ := sd.1 u.mem
      let v : Pt T := ⟨C,x,g,hx⟩
      have adj : Ordinary u v := ⟨sd,ux⟩
      rcases cut _ (ins hx) with inBand|z
      · exact .inl ⟨v,rfl,w.step (.edge w.conn.right inBand adj)⟩
      · exact .inr ⟨u,v,w,adj,z⟩
    · exact .inr done

private theorem chain_exit {B : Set V} {c : ℤ} (e : T.Chain a b q.A B)
    (cut : ∀ x, T.InBand a b x → T.InBand l h x ∨ T.z x = c)
    (out : c < l ∨ h < c) (endLevel : T.AtLevel B c) (w : Path l h p q) :
    ∃ u v, Path l h p u ∧ Ordinary u v ∧ v.z = c := by
  rcases first_exit e cut ⟨q,rfl,w⟩ with ⟨u,rfl,path⟩|done
  · have e' := endLevel u.mem
    have z := path.conn.right
    unfold InBand at z
    omega
  · exact done

theorem Path.trimBot [Finite V] (e : Path l h p q) (hp : l < p.z) :
    Path (l+1) h p q ∨ ∃ u v, Path (l+1) h p u ∧ Ordinary u v ∧ v.z = l := by
  induction e with
  | refl hx =>
    change l < T.z p.x at hp
    exact .inl (.refl ⟨by omega,hx.2⟩)
  | @step q r _ link ih =>
    rcases ih with w|done
    · cases link with
      | edge _ hr adj =>
        by_cases h' : l < T.z r.x
        · exact .inl (w.step (.edge w.conn.right ⟨by omega,hr.2⟩ adj))
        · exact .inr ⟨q,r,w,adj,by have := hr.1; change T.z r.x = l; omega⟩
      | @jump a b la bh j =>
        by_cases x : l < a
        · exact .inl (w.step (.jump (by omega) bh j))
        · have s : q.z = b := by
            have u : l+1 ≤ q.z := w.conn.right.1
            have := j.side
            omega
          obtain ⟨B,hB,chain⟩ := j.toBottom s
          have eq : a = l := by omega
          subst a
          exact .inr (chain_exit chain (by intro x hx; unfold InBand at *; omega) (.inl (by omega)) hB w)
    · exact .inr done

theorem Path.trimTop [Finite V] (e : Path l h p q) (hp : p.z < h) :
    Path l (h-1) p q ∨ ∃ u v, Path l (h-1) p u ∧ Ordinary u v ∧ v.z = h := by
  induction e with
  | refl hx =>
    change T.z p.x < h at hp
    exact .inl (.refl ⟨hx.1,by omega⟩)
  | @step q r _ link ih =>
    rcases ih with w|done
    · cases link with
      | edge _ hr adj =>
        by_cases h' : T.z r.x < h
        · exact .inl (w.step (.edge w.conn.right ⟨hr.1,by omega⟩ adj))
        · exact .inr ⟨q,r,w,adj,by have := hr.2; change T.z r.x = h; omega⟩
      | @jump a b la bh j =>
        by_cases x : b < h
        · exact .inl (w.step (.jump la (by omega) j))
        · have s : q.z = a := by
            have u : q.z ≤ h-1 := w.conn.right.2
            have := j.side
            omega
          obtain ⟨B,hB,chain⟩ := j.toTop s
          have eq : b = h := by omega
          subst b
          exact .inr (chain_exit chain (by intro x hx; unfold InBand at *; omega) (.inr (by omega)) hB w)
    · exact .inr done

end Toronto.Tree
