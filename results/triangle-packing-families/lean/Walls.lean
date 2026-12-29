import Region

namespace TrianglePacking.Slit
noncomputable section

variable {m : ℕ} {J K W : ℤ} {ε : ℝ} {f : Site → Point}

def ceiling (ε x : ℝ) := ε*H-v (x-ε/2)

theorem walls {a : Site} {s : Point}
    (h0 : 0 ≤ (a.2+K : ℤ)*(H : ℝ)+s.2)
    (h1 : s.2 ≤ 2*H*((a.1+J : ℤ)+s.1))
    (h2 : s.2 ≤ 2*H*((m-1-(a.1+J)-(a.2+K) : ℤ)+ε-s.1)) :
    inside ((m : ℝ)-1+ε) (pos a+s+pos (J,K)) := by
  simp only [inside,pos,Prod.fst_add,Prod.snd_add,show √3 = 2*H by unfold H; ring]
  push_cast at h0 h1 h2
  exact ⟨by linarith,by linarith,by linarith⟩

theorem wall_bound {j : ℤ} {u z : ℝ} (hj : 0 ≤ j) (hu : -1 ≤ u)
    (hz : z ≤ ε*H) (he : 0 < ε) (he' : ε < 0.1) (hb : j ≤ 1 → 0 ≤ u ∧ z = 0) :
    z ≤ 2*H*((j : ℝ)+u) := by
  have hp := height_lb
  by_cases h : j ≤ 1
  · obtain ⟨hu',rfl⟩ := hb h
    have : (0 : ℝ) ≤ (j : ℝ)+u := add_nonneg (by exact_mod_cast hj) hu'
    exact mul_nonneg (by linarith) this
  have h' : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  nlinarith

theorem slab_walls (he : 0 < ε) (he' : ε < 0.1) (hk : 1 ≤ K)
    (hl : W+5*K ≤ J) (hr : J+W+5*K ≤ m-1)
    (hf : Span (fun _ => 0) (ceiling ε) 0 (ε,0) K W f) (a : Site)
    (ha : a ∈ region m J K) :
    inside ((m : ℝ)-1+ε) (slab f (-1) (ε/2) (ε*H) K a + pos (J,K)) := by
  obtain ⟨hj,hr',hm⟩ := mem_region.mp ha
  have hd : 0 ≤ (m-1-(a.1+J)-(a.2+K) : ℤ) := by omega
  have hp : 0 ≤ H := by linarith [height_lb]
  have h0 : 0 ≤ ((a.2+K : ℤ) : ℝ)*H := mul_nonneg (by exact_mod_cast hr') hp
  unfold slab
  split_ifs with hl' hu'
  · omega
  · apply walls
    · exact add_nonneg h0 (mul_nonneg he.le hp)
    · dsimp
      have hj' : (0 : ℝ) ≤ ↑(a.1+J : ℤ) := by exact_mod_cast hj
      nlinarith
    · dsimp
      have hd' : (0 : ℝ) ≤ ↑(m-1-(a.1+J)-(a.2+K) : ℤ) := by exact_mod_cast hd
      nlinarith
  have hs : strip K a := by rw [strip,abs_le]; omega
  obtain ⟨hu,hz,hb⟩ := hf.ok a
  have hv : (f a).2 ≤ ε*H := hb.trans (sub_le_self _ (v_bounds _).1)
  apply walls
  · exact add_nonneg h0 hz
  · apply wall_bound hj (abs_le.mp hu).1 hv he he'
    intro h
    rw [hf.left _ hs (by omega)]
    simp
  · rw [add_sub_assoc]
    apply wall_bound hd (by linarith [(abs_le.mp hu).2]) hv he he'
    intro h
    rw [hf.right _ hs (by omega)]
    simp

theorem box_walls {R : ℤ} (he : 0 < ε) (hk : 10*R ≤ K) (hR : 1 ≤ R)
    (hl : 5*K ≤ J) (hr : J+5*K ≤ m-1)
    (x : Point) (hx : |x.1| ≤ R ∧ |x.2| ≤ R) :
    inside ((m : ℝ)-1+ε) (x + pos (J,K)) := by
  have hk' : 10*(R : ℝ) ≤ K := by exact_mod_cast hk
  have hr' : (J : ℝ)+5*K ≤ m-1 := by exact_mod_cast hr
  have hl' : 5*(K : ℝ) ≤ J := by exact_mod_cast hl
  have hp : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hh := height_lb
  have hh' : H ≤ 1 := by nlinarith [height_sq]
  rw [abs_le,abs_le] at hx
  simp only [inside,pos,Prod.fst_add,Prod.snd_add,show √3 = 2*H by unfold H; ring]
  have h1 : (R : ℝ) ≤ H*K := by nlinarith
  have h2 : (R : ℝ) ≤ 2*H*(x.1+J) := by nlinarith
  have h3 : (R : ℝ) ≤ 2*H*((m : ℝ)-1+ε-x.1-J-K) := by nlinarith
  exact ⟨by linarith,by linarith,by linarith⟩

end
end TrianglePacking.Slit
