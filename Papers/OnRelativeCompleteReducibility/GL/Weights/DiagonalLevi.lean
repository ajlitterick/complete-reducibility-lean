import Papers.OnRelativeCompleteReducibility.GL.Weights.WeightOrder

/-! # A diagonal torus inside a Levi fixes the representative itself -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

open Matrix

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- Commutation with the diagonal units forces a matrix to be diagonal
as soon as there is a unit other than 1. -/
theorem GL.diagonal_of_commute_units {n : Type} [Fintype n] [DecidableEq n]
    [Nontrivial kˣ] (g : GL n k)
    (h : ∀ d : n → kˣ, g * GeneralLinearGroup.diagonal d = GeneralLinearGroup.diagonal d * g) :
    ∀ i j, i ≠ j → g.val i j = 0 := by
  intro i j hij
  obtain ⟨u, hu⟩ := exists_ne (1 : kˣ)
  let d : n → kˣ := fun l => if i = l then u else 1
  have he := congrArg (fun x : GL n k => x.val i j) (h d)
  change (g.val * diagonal (fun l => (d l : k))) i j =
    (diagonal (fun l => (d l : k)) * g.val) i j at he
  rw [mul_diagonal, diagonal_mul] at he
  simp only [d, hij, ↓reduceIte, Units.val_one, mul_one] at he
  by_contra hn
  exact hu (Units.ext (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm)))

/-- In contrast with containment in a parabolic, no unipotent
adjustment is needed when the torus lies in the Levi. -/
theorem GL.exists_cocharOfWeights_of_le_levi {n : ℕ}
    (c : Cocharacter k (Spec[k] (GLHopf k (Fin n))))
    (h : ∀ d : Fin n → kˣ, GL.ofMatrix k (GeneralLinearGroup.diagonal d) ∈
      dynamicLevi k (GLHopf k (Fin n)) c) :
    ∃ w : Fin n → ℤ, c = GL.cocharOfWeights k w := by
  apply GL.exists_cocharOfWeights_of_diagonal
  rw [cocharFactorsThrough_iff_forall_cocharEval]
  intro t
  rw [← glPoint_pointsEquiv (cocharEval (k := k) c t)]
  refine (isLinearSplit_gl k n).torus_of_diagonal _ (Subgroup.mem_top _) ?_
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
  simp at ha
  have : Nontrivial kˣ := ⟨Units.mk0 a ha.1, 1, fun h => ha.2 (congrArg Units.val h)⟩
  apply GL.diagonal_of_commute_units
  intro d
  let g := GeneralLinearGroup.diagonal d
  have hm : Spec.mapMulEquiv ((GLHopf.pointsEquiv k k (Fin n)).symm g) ∈
      dynamicLevi k (GLHopf k (Fin n)) c := h d
  rw [mem_dynamicLevi_mapMulEquiv_iff, mem_leviSubgroup_iff_commute] at hm
  have he := congrArg (GLHopf.pointsEquiv k k (Fin n)) (hm t)
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply] at he
  exact he

end AlgebraicGeometry.GroupScheme
