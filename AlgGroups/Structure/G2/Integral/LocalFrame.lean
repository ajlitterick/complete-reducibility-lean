import AlgGroups.Structure.G2.Integral.LocalPivot

/-! # Rigidity of a four-vector frame

After fixing the end vectors, the images of basis vectors 1 and 2
give a determinant-one matrix. This matrix determines the entire
isometry, including in residue characteristic two.
-/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R] {S : Subgroup (Transform R)}
  {x y : V R} {g : Transform R}

structure FixesEnds (g : Transform R) : Prop extends Preserves g where
  first : g (unitAxis R 0) = unitAxis R 0
  last : g (unitAxis R 6) = unitAxis R 6

lemma FixesEnds.mul {u : Transform R} (hu : FixesEnds u) (h : FixesEnds g) :
    FixesEnds (u*g) :=
  ⟨hu.toPreserves.mul h.toPreserves,by rw [mul_apply_eq_comp,h.first,hu.first],
    by rw [mul_apply_eq_comp,h.last,hu.last]⟩

lemma FixesEnds.up (t : R) : FixesEnds (SplitG2.up t) := by
  refine ⟨preserves_up t,?_,?_⟩ <;> ext i <;> fin_cases i <;> simp [unitAxis,up_apply]

lemma FixesEnds.down (t : R) : FixesEnds (SplitG2.down t) := by
  refine ⟨preserves_down t,?_,?_⟩ <;> ext i <;> fin_cases i <;> simp [unitAxis,down_apply]

namespace FixesEnds

variable (h : FixesEnds g)
include h

lemma coord0 (x : V R) : g x 0 = x 0 := by
  have he := h.pair (unitAxis R 6) x
  rw [h.last] at he
  simpa [B,unitAxis] using he

lemma coord6 (x : V R) : g x 6 = x 6 := by
  have he := h.pair (unitAxis R 0) x
  rw [h.first] at he
  simpa [B,unitAxis] using he

lemma coord3 (x : V R) : g x 3 = x 3 := by
  have he := h.tri (unitAxis R 0) (unitAxis R 6) x
  rw [h.first,h.last] at he
  simpa [f,volume,unitAxis] using he

lemma first_block {i : Fin 7} (hi : i = 1 ∨ i = 2) :
    g (unitAxis R i) 0 = 0 ∧ g (unitAxis R i) 3 = 0 ∧ g (unitAxis R i) 4 = 0 ∧
      g (unitAxis R i) 5 = 0 ∧ g (unitAxis R i) 6 = 0 := by
  have he (j : Fin 7) :
      f (unitAxis R 0) (g (unitAxis R i)) (unitAxis R j) = 0 := by
    obtain ⟨z,hz⟩ := g.surjective (unitAxis R j)
    rw [← hz,← h.first,h.tri]
    rcases hi with rfl|rfl <;> simp [f,volume,unitAxis]
  have h4 := he 5
  have h5 := he 4
  simp [f,volume,unitAxis] at h4 h5
  rw [h.coord0,h.coord3,h.coord6]
  rcases hi with rfl|rfl <;> simp [unitAxis,h4,h5]

lemma determinant :
    g (unitAxis R 1) 1 * g (unitAxis R 2) 2 -
      g (unitAxis R 1) 2 * g (unitAxis R 2) 1 = 1 := by
  have he := h.tri (unitAxis R 6) (unitAxis R 1) (unitAxis R 2)
  rw [h.last] at he
  simpa [f,volume,h.coord0,h.coord3,unitAxis] using congrArg Neg.neg he

/-- There are enough evaluations of B and f to recover all seven
coordinates without dividing by the polar coefficient 2. -/
theorem eq_one (h1 : g (unitAxis R 1) = unitAxis R 1)
    (h2 : g (unitAxis R 2) = unitAxis R 2) : g = 1 := by
  apply LinearEquiv.ext
  intro x
  have p := h.pair (unitAxis R 1) x
  have q' := h.pair (unitAxis R 2) x
  have u := h.tri (unitAxis R 6) (unitAxis R 1) x
  have v := h.tri (unitAxis R 6) (unitAxis R 2) x
  rw [h1] at p
  rw [h2] at q'
  rw [h.last,h1] at u
  rw [h.last,h2] at v
  simp [B,unitAxis] at p q'
  simp [f,volume,unitAxis] at u v
  change g x = x
  ext i
  fin_cases i
  · exact h.coord0 _
  · exact v
  · exact u
  · exact h.coord3 _
  · exact q'
  · exact p
  · exact h.coord6 _

end FixesEnds

end SplitG2
