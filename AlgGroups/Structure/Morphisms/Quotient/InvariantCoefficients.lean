import AlgGroups.Structure.Morphisms.Quotient.InvariantFunctions

/-! # Finite-dimensional pieces of the invariant regular representation

Functions in a finite subcomodule are linear combinations of its matrix
coefficients. Right invariant functions yield a representation that kills
the subgroup, even on scheme points.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.GroundQuotient

variable {F D E : Type u} [Field F] [CommRing D] [HopfAlgebra F D]
  [CommRing E] [Algebra F E]
variable {V : Type u} [AddCommGroup V] [Module F V] {m : ℕ}
  (ρ : Comodule F D V) (b : Module.Basis (Fin m) F V) (ιV : V →ₗ[F] D)
  (hιV : ∀ v, ιV.rTensor D (ρ.coact v) = Coalgebra.comul (R := F) (ιV v))

include hιV in
private theorem mem_matrix_range (v : V) :
    ιV v ∈ (ρ.glBialgHom b).toAlgHom.range := by
  have hb (j : Fin m) : ιV (b j) ∈ (ρ.glBialgHom b).toAlgHom.range := by
    have hc := congrArg (TensorProduct.lid F D).toLinearMap
      (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := F) (A := D)) (ιV (b j)))
    simp only [LinearMap.comp_apply,TensorProduct.mk_apply,LinearEquiv.coe_toLinearMap,
      TensorProduct.lid_tmul,one_smul] at hc
    rw [← hιV,ρ.coact_basis b j,map_sum,map_sum,map_sum] at hc
    rw [← hc]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,TensorProduct.lid_tmul]
    refine Subalgebra.smul_mem _ ?_ _
    exact ⟨glX F (Fin m) i j,ρ.glBialgHom_glX b i j⟩
  rw [← b.sum_repr v,map_sum]
  refine Subalgebra.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Subalgebra.smul_mem _ (hb j) _

include hιV in
private theorem matrix_constant (q : D →ₐ[F] E) (hi : Function.Injective ιV)
    (hr : ∀ v, rightDifference q (ιV v) = 0) :
    q.comp (ρ.glBialgHom b).toAlgHom =
      (1 : WithConv (D →ₐ[F] E)).ofConv.comp (ρ.glBialgHom b).toAlgHom := by
  have ht (v : V) : q.toLinearMap.lTensor V (ρ.coact v) = v ⊗ₜ[F] (1 : E) := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := E) ιV hi
    rw [← LinearMap.comp_apply,LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor,LinearMap.comp_apply,hιV,LinearMap.rTensor_tmul]
    exact sub_eq_zero.mp (hr v)
  apply glHopf_algHom_ext
  intro i j
  change q (ρ.glBialgHom b (glX F (Fin m) i j)) =
    algebraMap F E (Coalgebra.counit (R := F) (ρ.glBialgHom b (glX F (Fin m) i j)))
  rw [ρ.glBialgHom_glX,ρ.counit_matrixCoeff]
  have he (z : V ⊗[F] D) :
      q (TensorProduct.lid F D ((b.coord i).rTensor D z)) =
      TensorProduct.lid F E ((b.coord i).rTensor E (q.toLinearMap.lTensor V z)) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,map_add,map_add,hx,hy]
    | tmul v d => rw [LinearMap.rTensor_tmul,TensorProduct.lid_tmul,LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul,TensorProduct.lid_tmul,map_smul]; rfl
  rw [Comodule.matrixCoeff,LinearEquiv.coe_toLinearMap,he,ht,LinearMap.rTensor_tmul,TensorProduct.lid_tmul]
  by_cases h : i = j <;> simp [Module.Basis.coord_apply,h]

/-- Capture a finite collection of invariant functions in the image of
a ground representation which is trivial on the subgroup. -/
theorem finite_model (q : D →ₐ[F] E)
    (hr : ∀ a, leftDifference q a = 0 → rightDifference q a = 0)
    (S : Finset (leftInvariants q).toSubmodule) :
    ∃ (n : ℕ) (f : GLHopf F (Fin n) →ₐc[F] D),
      (∀ x ∈ S, x.val ∈ f.toAlgHom.range) ∧
      q.comp f.toAlgHom = (1 : WithConv (D →ₐ[F] E)).ofConv.comp f.toAlgHom := by
  let W := leftInvariants q
  obtain ⟨U,hU,hS⟩ := W.toComodule.exists_fg_subcomodule_containing S
  let ιU := W.toSubmodule.subtype ∘ₗ U.toSubmodule.subtype
  have hi : Function.Injective ιU :=
    W.toSubmodule.subtype_injective.comp U.toSubmodule.subtype_injective
  have hιU (v : U.toSubmodule) :
      ιU.rTensor D (U.toComodule.coact v) = Coalgebra.comul (R := F) (ιU v) := by
    rw [LinearMap.rTensor_comp,LinearMap.comp_apply,U.toComodule_coact,W.toComodule_coact]
    rfl
  let b := Module.finBasis F U.toSubmodule
  refine ⟨_,U.toComodule.glBialgHom b,fun x hx =>
    mem_matrix_range U.toComodule b ιU hιU ⟨x,hS x hx⟩,
    matrix_constant U.toComodule b ιU hιU q hi ?_⟩
  exact fun v => hr (ιU v) v.val.property
end AlgebraicGeometry.GroupScheme.GroundQuotient
