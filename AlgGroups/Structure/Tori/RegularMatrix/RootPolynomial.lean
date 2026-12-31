import AlgGroups.Structure.RootSubgroups.ProductIso
import AlgGroups.Structure.RootSubgroups.Steinberg
import AlgGroups.Structure.Tori.RegularMatrix.Conjugation

/-! # The matrix polynomial of a root subgroup and its derivative -/

open CategoryTheory AlgebraicGeometry WithConv Polynomial
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]
  {n : Type} [Fintype n] [DecidableEq n] (m : GLHopf k n →ₐc[k] A)
  (I : Ideal A) [I.IsHopfIdeal k] (hr : IsReductive k (Spec[k] A)) (ht : IsMaxTorusIdeal k A I)
  {α : CharLattice k I} (hα : α ∈ rootSet I ht.isTorus)
local notation "M" => ptMatrix m
local notation "U" => rootPt I hr ht hα
local notation "D" => rootDer I hr ht hα

noncomputable def rootPoly (i j : n) : Polynomial k :=
  (GaHopf.equivPoly k).symm (rootComorph I hr ht hα (m (glX k n i j)))

theorem rootPoly_eval (s : k) (i j : n) :
    (rootPoly m I hr ht hα i j).eval s = M (U s) i j := rfl

theorem rootPoly_coeff (i j : n) :
    (rootPoly m I hr ht hα i j).coeff 1 = tangent m D i j := by
  change _ = 1 * (rootPoly m I hr ht hα i j).coeff 1
  rw [one_mul]

theorem rootPoly_derivative (s : k) (i j : n) :
    (derivative (rootPoly m I hr ht hα i j)).eval s = (tangent m D * M (U s)) i j := by
  have h : taylor s (rootPoly m I hr ht hα i j) =
      ∑ l, rootPoly m I hr ht hα i l * C (M (U s) l j) := by
    apply Polynomial.funext
    intro t
    simp only [taylor_eval,eval_finsetSum,eval_mul,eval_C,rootPoly_eval,rootPt_add,
      ptMatrix_mul,Matrix.mul_apply]
  rw [← taylor_coeff_one,h,finsetSum_coeff,Matrix.mul_apply]
  simp only [coeff_mul_C,rootPoly_coeff]

end AlgebraicGeometry.GroupScheme.StableTorus
