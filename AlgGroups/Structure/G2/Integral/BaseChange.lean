import AlgGroups.Structure.Morphisms.HopfQuotientBaseChange
import AlgGroups.Structure.G2.Integral.Smooth
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # The integral model commutes with all base changes -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

/-- A flat augmented algebra is faithfully flat. -/
theorem faithfullyFlat_of_augmentation {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Flat R A] (ε : A →ₐ[R] R) : Module.FaithfullyFlat R A := by
  refine ⟨fun I hm he => ?_⟩
  have hi : I • (⊤ : Submodule R A) ≤ Submodule.comap ε.toLinearMap I := by
    refine Submodule.smul_le.mpr ?_
    intro r hr a _
    change ε (r • a) ∈ I
    rw [map_smul,smul_eq_mul]
    exact I.mul_mem_right _ hr
  rw [he] at hi
  have hh : ε 1 ∈ I := hi (Submodule.mem_top (x := 1))
  rw [map_one] at hh
  exact hm.ne_top ((Ideal.eq_top_iff_one I).mpr hh)

end AlgebraicGeometry.GroupScheme

namespace SplitG2

variable (R T : Type u) [CommRing R] [CommRing T] [Algebra R T]

theorem integral_faithfullyFlat : Module.FaithfullyFlat R (IntegralCoord R) := by
  have := integral_smooth R
  exact faithfullyFlat_of_augmentation (Bialgebra.counitAlgHom R _)

noncomputable def integralEquiv : IntegralCoord T ≃ₐc[T] T ⊗[R] IntegralCoord R :=
  hopfQuotientBaseChange (scalarEquiv R T (Fin 7)) (relationIdeal R)
    (relationIdeal T) (relationIdeal_baseChange R T).symm

lemma integralEquiv_entry (i j : Fin 7) :
    integralEquiv R T (Ideal.Quotient.mk (relationIdeal T) (glX T _ i j)) =
      1 ⊗ₜ[R] Ideal.Quotient.mk (relationIdeal R) (glX R _ i j) := by
  change (Algebra.TensorProduct.tensorQuotientEquiv (R := R) T (GLHopf R (Fin 7)) T
    (relationIdeal R)).symm
      (Ideal.Quotient.mk _ (scalarEquiv R T (Fin 7) (glX T _ i j))) = _
  rw [scalarEquiv_glX,Algebra.TensorProduct.tensorQuotientEquiv_symm_apply_tmul]

noncomputable def coordMap : IntegralCoord R →ₐ[R] IntegralCoord T :=
  (((integralEquiv R T).symm.toAlgEquiv.toAlgHom).restrictScalars R).comp
    Algebra.TensorProduct.includeRight

lemma coordMap_apply (x : IntegralCoord R) :
    coordMap R T x = (integralEquiv R T).symm (1 ⊗ₜ[R] x) := rfl

lemma coordMap_injective (h : Function.Injective (algebraMap R T)) :
    Function.Injective (coordMap R T) := by
  have := integral_faithfullyFlat R
  exact (integralEquiv R T).symm.injective.comp
    (Algebra.TensorProduct.includeRight_injective (B := IntegralCoord R) h)

lemma coordMap_entry (i j : Fin 7) :
    coordMap R T (Ideal.Quotient.mk (relationIdeal R) (glX R _ i j)) =
      Ideal.Quotient.mk (relationIdeal T) (glX T _ i j) := by
  rw [coordMap_apply,← integralEquiv_entry,BialgEquiv.symm_apply_apply]

end SplitG2
