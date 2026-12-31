import Residues
import Geometry


open Complex Graham.Germs
namespace Graham.Axes
variable {E : Subfield ℂ}

lemma direction (e : Closed E) (x : ℝ) (hx : (x:ℂ) ∈ E) (h : |x| < 1) :
    ∃ v, UnitIn E v ∧ v.re = x := by
  have u := tip_unit e hx h
  exact ⟨tip x * -I,u.mul ⟨E.neg_mem e.i,by simp⟩,by simp [tip]⟩

lemma project (l : List ℂ) (v : ℂ) (r : ℝ) :
    (l.map fun x => 2*r*(x*v).re).sum = 2*r*(l.sum*v).re := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.sum_cons,List.sum_cons,ih,add_mul,add_re,mul_add]

/-- The interval conclusion from the finite translate cover. P x j can
be read as m(x) ≥ exp(-jH), with no assumption that m never vanishes. -/
theorem forcing_interval {J : Type} [Finite J] [Nonempty J]
    (e : Closed E) (q : J → ℂ) (hq : ∀ j, UnitIn E (q j)) (r : ℝ)
    (hr : 0 < r) (er : (r:ℂ) ∈ E) (P : ℝ → ℕ → Prop)
    (mono : ∀ {x i j}, P x i → i ≤ j → P x j) (zero : P 0 0)
    (sub : ∀ {a b i j}, b ≤ a → P a i → P b j → P (a-b) (i+j))
    (cover : ∀ v, UnitIn E v → ∃ j, P (2*r*|(q j*v).re|) 1) :
    ∃ (ε : ℝ) (M : ℕ), 0 < ε ∧ ∀ z : ℝ, (z:ℂ) ∈ E → 0 ≤ z → z < ε → P z (4*M) := by
  classical
  obtain ⟨S,hS⟩ := spanning e.i q hq
  let k (f : S → J) (s : S) := q (f s) * s.val.val
  obtain ⟨d,M,hd,hm,h⟩ := bounded_words k hS
  refine ⟨min (2*r*d) (2*r*(1/(4*M))),M,by positivity,?_⟩
  intro z ez hz small
  obtain ⟨a,b⟩ := lt_min_iff.mp small
  have t : 0 < (2*r*d:ℝ) := by positivity
  obtain ⟨v,hv,vx⟩ := direction e (z/(2*r*d)) (by
    push_cast
    exact E.div_mem ez (E.mul_mem (E.mul_mem (by exact_mod_cast natCast_mem E 2) er)
      (natCast_mem E d))) (by rw [abs_of_nonneg (by positivity),div_lt_one t]; exact a)
  choose f hf using fun s : S => cover _ (s.val.property.mul hv)
  let u (s : S) := 2*r*|(k f s*v).re|
  have hu (s : S) : P (u s) 1 := by simpa only [u,k,mul_assoc] using hf s
  obtain ⟨s,hs⟩ := uniform_projection _ hd hm (h f) v hv.2
  let _ : Nonempty S := ⟨s⟩
  obtain ⟨m,_,maxi⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have high : z < u m :=
    (b.trans_le (mul_le_mul_of_nonneg_left hs (by positivity))).trans_le (maxi s (by simp))
  obtain ⟨l,w,le,len⟩ := h f 1 (.inl rfl)
  apply mono (i := 4*(l.map fun x => 2*r*(x*v).re).length) _ (by simpa using le)
  refine signed_cost P mono zero sub (hu m) _ ?_ hz high ⟨0,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,eq⟩ := w y hy
    have eq' : |2*r*(y*v).re| = u i := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*r)]
      rcases eq with rfl|rfl <;> simp only [u,neg_mul,neg_re,abs_neg]
    rw [eq']
    exact ⟨maxi i (by simp),hu i⟩
  · rw [project,len,mul_one,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,vx]
    push_cast
    field_simp
    ring

#print axioms forcing_interval
end Graham.Axes
