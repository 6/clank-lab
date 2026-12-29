import Slab

namespace TrianglePacking.Slit
noncomputable section

theorem pos_add (a b : Site) : pos (a+b) = pos a + pos b := by
  ext <;> simp [pos] <;> ring

theorem anchor {τ P : ℝ} {K : ℤ} {g : Site → Point}
    (hp : 0 < P) (ht : v τ ≤ P) (hk : 1 ≤ K)
    (p : Patch g 1) (ha : ∀ a ∈ p.A, |a.2| ≤ K)
    (he : ∀ a ∉ p.A, g a = if a.2 ≤ K then pos a else pos a + (τ,P)) :
    Solvable τ P := by
  let d : Site := (0,K)
  let e := Equiv.subRight d
  let q : Patch (fun a => g (a+d) + -pos d) 1 :=
    p.map e (fun x => x + -pos d) (fun _ _ h => (sep.add ..).mpr h)
      (by intro a; simp [e])
  refine ⟨(2*K+1).toNat,by omega,hp,q.A,q.B,?_,q.card,q.apart,?_,
    fun _ _ _ _ hn => base_sep ht hn⟩
  · intro a ha'
    change a ∈ p.A.image e at ha'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha'
    have := abs_le.mp (ha b hb)
    simp only [e,Equiv.subRight_apply,Prod.snd_sub,d]
    omega
  · intro x hx a ha'
    have hn : a+d ∉ p.A := fun h => ha' (Finset.mem_image.mpr
      ⟨a+d,h,show e (a+d) = a by simp [e]⟩)
    have hh := q.clear _ hx _ ha'
    rw [he _ hn,pos_add] at hh
    have eh : (a+d).2 ≤ K ↔ a.2 ≤ 0 := by simp [d]
    simp only [eh] at hh
    unfold base
    split_ifs at hh ⊢ <;> convert hh using 1 <;> abel

theorem insert_seam {τ P : ℝ} {s t : Point} {b : Bool}
    (hp : 0 < P) (ht : v τ ≤ P)
    (hl : Bridge v (fun u => P-v (u-τ)) 0 s)
    (hr : Bridge v (fun u => P-v (u-τ)) t 0)
    (hs : zone v (fun u => P-v (u-τ)) s)
    (hu : zone v (fun u => P-v (u-τ)) t)
    (hd : v (turn b (t-s)).1 ≤ (turn b (t-s)).2)
    (hi : Solvable (turn b (t-s)).1 (turn b (t-s)).2) :
    Solvable τ P := by
  obtain ⟨L,hL,hf⟩ := frame hl hr (seam_span hs hu hd)
  obtain ⟨p⟩ := seam_patch hi
  obtain ⟨R,hR,hh⟩ := p.bounded
  let K := 10*R
  have hk : 1 ≤ K := by unfold K; omega
  obtain ⟨f,hf,he⟩ := hf K hk
  have hg := hf.slab_sep (z := 0) (τ := τ) (P := P) hk
    (fun _ => by simp) (fun _ => le_rfl) (by simpa)
  let q : Patch (slab f 0 τ P K) 1 := ⟨p.A,p.B,p.card,p.apart,
    place p hR hh le_rfl le_rfl hp.le (fun a => (hf.ok a).1) he⟩
  let D := Finset.Icc (-(L*K)) (L*K) ×ˢ Finset.Icc (-K) K
  have hd' (a : Site) : a ∈ D ↔ |a.1| ≤ L*K ∧ |a.2| ≤ K := by
    simp [D,abs_le]
  have ha : q.A ⊆ D := by
    intro a h
    obtain ⟨h1,h2⟩ := hh.1 _ h
    rw [hd']
    have hc : R ≤ K := by unfold K; omega
    exact ⟨h1.trans (by nlinarith),h2.trans hc⟩
  apply anchor hp ht hk (q.fill D ha hg)
  · exact fun a h => ((hd' a).mp h).2
  intro a h
  change a ∉ D at h
  rw [hd',abs_le,abs_le] at h
  unfold slab
  split_ifs
  · simp
  · omega
  · omega
  · rfl
  · have hx : f a = 0 := by
      rcases le_total a.1 (-(L*K)) with hx | hx
      · exact hf.left _ (by rw [strip,abs_le]; omega) hx
      · exact hf.right _ (by rw [strip,abs_le]; omega) (by omega)
    simp [hx]
  · omega

end
end TrianglePacking.Slit
