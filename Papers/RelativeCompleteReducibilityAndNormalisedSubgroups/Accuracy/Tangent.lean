import AlgGroups.Structure.Tori.RegularMatrix.Conjugation
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.SL

/-! # The scalar direction in the adjoint representation of SL₂ -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation "S" => slGroupIdeal k (Fin 2)
local notation "A" => GLHopf k (Fin 2) ⧸ S
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "q" => Bialgebra.Quotient.mkBialgHom (R := k) S
local notation "M" => Matrix (Fin 2) (Fin 2) k

open StableTorus
local notation "L" => PointDerivation k A

omit [CharP k 2] in
private theorem lower_tangent : ∃ x : L, tangent q x = !![0,0;1,0] := by
  obtain ⟨x,hx⟩ := exists_pointDerivation_of_inLieOf
    ((isLinearSplit_sl k 1).inLieOf_single (show (1 : Fin 2) ≠ 0 by decide))
  refine ⟨x,Matrix.ext fun i j => (hx i j).trans ?_⟩
  fin_cases i <;> fin_cases j <;> simp

omit [IsAlgClosed k] in
private theorem difference (t : k) {x : L} (hx : tangent q x = !![0,0;1,0]) :
    ∃ g : Pt, tangent q (Ad g x - x) = !![t,t^2;0,t] := by
  obtain ⟨g,hg,hi⟩ := upper_transvection t
  change ptMatrix q g = _ at hg
  change ptMatrix q g⁻¹ = _ at hi
  refine ⟨g,?_⟩
  rw [map_sub,tangent_ad,hx,act_apply,hg,hi,CharTwo.neg_eq,Matrix.mul_fin_two,Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two]

/-- A nonzero scalar matrix arises as a linear combination of two
differences Ad(g)x − x. -/
theorem scalar_tangent :
    ∃ (g h : Pt) (x : L) (r s : k), s ≠ 0 ∧
      tangent q ((Ad g x - x) - r • (Ad h x - x)) = s • (1 : M) := by
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
  obtain ⟨x,hx⟩ := lower_tangent (k := k)
  obtain ⟨g,hg⟩ := difference t hx
  obtain ⟨h,hh⟩ := difference 1 hx
  refine ⟨g,h,x,t^2,t-t^2,sub_ne_zero.mpr ?_,?_⟩
  · intro e
    exact ht.2 (mul_left_cancel₀ ht.1 (by rw [mul_one,← pow_two,← e]))
  · rw [map_sub,hg,map_smul,hh]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
