import LabelsData

namespace KST

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def label (m : Mask) (s t : Kind) : Nat := ((labelRows m)[s.val]?.getD #[])[t.val]?.getD unseen

private theorem label_diagonal :
    ∀ m ∈ maskList, ∀ s : Kind, label m s s = 0 := by decide +kernel

private theorem label_bound :
    ∀ m ∈ maskList, ∀ s t : Kind, label m s t ≤ unseen := by decide +kernel

private theorem label_step (m : Mask) :
    ∀ s i j : Kind, classArc m i j = true → label m s i < unseen →
      label m s j < unseen ∧ label m s j ≤ label m s i + 1 := by
  rcases m with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem label_previous (m : Mask) :
    ∀ s t : Kind, s ≠ t → label m s t < unseen →
      ∃ p : Kind, classArc m p t = true ∧ label m s p + 1 = label m s t := by
  rcases m with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem label_valid (m : Mask) : Labels m (label m) :=
  ⟨label_diagonal _ (mem_masks m), label_bound _ (mem_masks m), label_step m, label_previous m⟩

def weightedLabel (m : Mask) (i j : Kind) : Nat :=
  if label m i j = unseen then 0 else label m i j

private theorem label_sum :
    ∀ m ∈ maskList,
      total kinds (fun i => total kinds (fun j => (size i * size j) * weightedLabel m i j)) =
        (if cycles m then 8160857 else 8161011) := by decide +kernel

theorem values (m : Mask) (r : Bool) :
    wiener (form m r) = if cycles m then 8160857 else 8161011 := by
  have hval : wiener (candidate m) = if cycles m then 8160857 else 8161011 := by
    unfold wiener
    have hd (u v : Vertex) :
        distance (candidate m) u v = weightedLabel m u.1 v.1 :=
      distance_labels (label_valid m) u v
    simp only [hd, total_pairs_kind]
    exact label_sum _ (mem_masks m)
  cases r
  · exact hval
  · exact (wiener_reverse (candidate m)).trans hval

end KST
