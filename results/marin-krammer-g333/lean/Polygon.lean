import ArcFlow

/- Every continuous path admits a value computed by
   finite products of the recursion. This does not assume flatness. -/
namespace Marin.Paths
open Rigidity Set Metric
open Explicit (Mat)
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 1300000
local notation "A₀" => PowerSeries ℂ

variable (r : Root) (H : Mirror → Mat ℂ)

inductive Travel : {x y : X} → Path x y → Mat A₀ → Prop
  | refl (x) : Travel (Path.refl x) 1
  | arc {x y : X} {p : Path x y} {L} (h : Arc r p L) :
      Travel p (flow (rate H L) 1)
  | join {x y z : X} {p : Path x y} {q : Path y z} {M N} :
      Travel p M → Travel q N → Travel (p.trans q) (N*M)
  | hom {x y : X} {p q : Path x y} {M} : Travel p M → p.Homotopic q → Travel q M

variable {x y : X}

lemma blend {B : Set V} (h : Convex ℝ B) (t : I) {a b} (ha : a ∈ B) (hb : b ∈ B) :
    (1-(t:ℝ)) • a + (t:ℝ) • b ∈ B :=
  h ha hb (sub_nonneg.mpr t.property.2) t.property.1 (by ring)

lemma in_ball (p : Path x y) {B : Set V} (h : Convex ℝ B) (reg : B ⊆ {v | Regular v})
    (hp : ∀ t, (p t).val ∈ B) : ∃ M, Travel r H p M := by
  have hx : x.val ∈ B := by simpa using hp 0
  have hy : y.val ∈ B := by simpa using hp 1
  let q : Path x y := {
    toFun := fun t => ⟨_,reg (blend h t hx hy)⟩
    continuous_toFun := by apply Continuous.subtype_mk; fun_prop
    source' := by apply Subtype.ext; simp
    target' := by apply Subtype.ext; simp }
  have hq (t : I) : (q t).val ∈ B := blend h t hx hy
  have same : q.Homotopic p := by
    refine ⟨{
      toFun := fun z => ⟨_,reg (blend h z.1 (hq z.2) (hp z.2))⟩
      continuous_toFun := by apply Continuous.subtype_mk; fun_prop
      map_zero_left := by intro; apply Subtype.ext; simp
      map_one_left := by intro; apply Subtype.ext; simp
      prop' := by
        intro t u hu
        apply Subtype.ext
        rcases hu with hu|hu
        · rw [hu]; simp [sub_smul]
        · rw [Set.mem_singleton_iff] at hu; rw [hu]; simp [sub_smul] }⟩
  let L := fun a t => (form r a y - form r a x) / form r a (q.extend t)
  have arc : Arc r q L := by
    intro a
    have nz (t) : form r a (q.extend t) ≠ 0 := (complement r _).mp (q.extend t).property a
    let f := fun t : ℝ => form r a x + (t:ℂ) * (form r a y - form r a x)
    have eq (t : I) : f t = form r a (q t) := by
      unfold f form
      split_ifs <;> simp [q,Complex.real_smul] <;> ring
    refine ⟨continuous_const.div ((form_cont r a).comp q.continuous_extend) nz,f,eq,?_⟩
    intro t ht
    have e : f t = form r a (q.extend t) := by rw [q.extend_extends ht]; exact eq ⟨t,ht⟩
    dsimp only [L]
    rw [e,div_mul_cancel₀ _ (nz t)]
    simpa [f] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
      (form r a y - form r a x)).const_add (form r a x)
  exact ⟨_,.hom (.arc arc) same⟩

lemma travel_total (p : Path x y) : ∃ M, Travel r H p M := by
  have op : IsOpen {v | Regular v} := by
    unfold Regular
    simp only [setOf_and]
    repeat' first | apply IsOpen.inter | apply isOpen_ne_fun
    all_goals fun_prop
  choose ε pos inside using fun t => Metric.isOpen_iff.mp op (p t).val (p t).property
  let U := fun s => (fun t => (p t).val) ⁻¹' ball (p s).val (ε s)
  obtain ⟨t,start,inc,⟨n,done⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := U) (fun _ => isOpen_ball.preimage (continuous_subtype_val.comp p.continuous))
    (fun a _ => mem_iUnion.mpr ⟨a,mem_ball_self (pos a)⟩)
  have build (k) : ∃ (u : Path (t 0) (t k)), ∃ M, Travel r H (u.map p.continuous) M := by
    induction k with
    | zero => exact ⟨Path.refl _,1,.refl _⟩
    | succ k ih =>
      obtain ⟨u,M,hM⟩ := ih
      have ab := inc (Nat.le_succ k)
      let v : Path (t k) (t (k+1)) := {
        toFun := fun s => min (t (k+1)) (max (t k) s)
        continuous_toFun := by fun_prop
        source' := by simp [min_eq_right ab]
        target' := by simp; exact Or.inr (t (k+1)).property.2 }
      obtain ⟨i,hi⟩ := sub k
      obtain ⟨N,hN⟩ := in_ball r H (v.map p.continuous) (convex_ball _ _) (inside i)
        (fun s => hi (show v s ∈ Icc (t k) (t (k+1)) from
          ⟨le_min ab (le_max_left _ _),min_le_left _ _⟩))
      exact ⟨u.trans v,N*M,by rw [Path.map_trans]; exact .join hM hN⟩
  have fin := build n
  rw [start,done n le_rfl] at fin
  obtain ⟨u,M,h⟩ := fin
  have cast {a b c d : X} (q : Path a b) (e : c = a) (f : d = b)
      (k : Travel r H q M) : Travel r H (q.cast e f) M := by subst c d; exact k
  have h' : Travel r H (p.reparam u u.continuous u.source u.target) M :=
    cast _ p.source.symm p.target.symm h
  exact ⟨M,.hom h' ⟨(Path.Homotopy.reparam p u u.continuous u.source u.target).symm⟩⟩

#print axioms travel_total
end
end Marin.Paths
