import AlgGroups.Structure.G2.Forms.Planes

/-! # Redundancy of the extra direct sums in Theorem A.1 -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k] {U W : Space k} {x : V k} {g h : Transform k}

open Submodule

lemma swap_apply_rev (x : V k) (i : Fin 7) : swapAB x i = -x i.rev := by
  fin_cases i <;> rfl

lemma mem_rear {m : ℕ} : x ∈ rear k m ↔ ∀ i : Fin 7, i.val < 7 - m → x i = 0 := by
  rw [rear, mem_send, swap_symm, mem_coordinatePrefix]
  simp only [swap_apply_rev, neg_eq_zero]
  constructor
  · intro h i hi
    have := h i.rev (by rw [Fin.val_rev]; omega)
    rwa [Fin.rev_rev] at this
  · intro h i hi
    exact h i.rev (by rw [Fin.val_rev]; omega)

lemma front_rear_compl {m n : ℕ} (he : m + n = 7) :
    IsCompl (front k m) (rear k n) := by
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
  constructor
  · intro x hx hy
    ext i
    by_cases hi : m ≤ i.val
    · exact hx i hi
    · exact mem_rear.mp hy i (by omega)
  · intro x _
    let y : V k := fun i => if i.val < m then x i else 0
    refine mem_sup.mpr ⟨y, ?_, x - y, mem_rear.mpr ?_, add_sub_cancel _ _⟩
    · exact fun _ h => ite_eq_right (not_lt.mpr h)
    · intro i hi
      simp [y, show i.val < m by omega]

lemma delta_rear_one : delta (rear k 1) = rear k 3 := by
  rw [rear, ← preserves_swapAB.send_delta, delta_front_one]

lemma perp_rear_one : perp (rear k 1) = rear k 6 := by
  rw [rear, ← preserves_swapAB.send_perp, perp_front_1]

lemma perp_rear_two : perp (rear k 2) = rear k 5 := by
  rw [rear, ← preserves_swapAB.send_perp, perp_front_2]

lemma perp_rear_three : perp (rear k 3) = rear k 4 := by
  rw [rear, ← preserves_swapAB.send_perp, perp_front_3]

/-- In A.1(i) one disjointness test suffices. -/
theorem sums_plane (hu : Singular U) (hd : Module.finrank k U = 2)
    (hw : Singular W) (he : Module.finrank k W = 2) (hc : Disjoint U (perp W)) :
    IsCompl U (perp W) ∧ IsCompl W (perp U) := by
  obtain ⟨g,hg,h1,h2⟩ := singular_planes hu hd hw he hc
  refine ⟨(send g).isCompl_iff.mpr ?_, (send g).isCompl_iff.mpr ?_⟩
  · rw [hg.send_perp, h1, h2, perp_rear_two]
    exact front_rear_compl (by decide)
  · rw [hg.send_perp, h1, h2, perp_front_2]
    exact (front_rear_compl (by decide)).symm

/-- In A.1(ii) the pairing on the two singular lines already
forces both direct sums involving the three-spaces. -/
theorem sums_line (hu : Singular U) (hd : Module.finrank k U = 1)
    (hw : Singular W) (he : Module.finrank k W = 1) (hc : Disjoint U (perp W)) :
    IsCompl U (perp W) ∧ IsCompl W (perp U) ∧
      IsCompl (delta U) (perp (delta W)) ∧ IsCompl (delta W) (perp (delta U)) := by
  obtain ⟨g,hg,h1,h2⟩ := singular_lines hu hd hw he hc
  refine ⟨(send g).isCompl_iff.mpr ?_, (send g).isCompl_iff.mpr ?_,
    (send g).isCompl_iff.mpr ?_, (send g).isCompl_iff.mpr ?_⟩
  · rw [hg.send_perp, h1, h2, perp_rear_one]
    exact front_rear_compl (by decide)
  · rw [hg.send_perp, h1, h2, perp_front_1]
    exact (front_rear_compl (by decide)).symm
  · rw [hg.send_perp, hg.send_delta, hg.send_delta, h1, h2, delta_front_one,
      delta_rear_one, perp_rear_three]
    exact front_rear_compl (by decide)
  · rw [hg.send_perp, hg.send_delta, hg.send_delta, h1, h2, delta_front_one,
      delta_rear_one, perp_front_3]
    exact (front_rear_compl (by decide)).symm

end SplitG2
