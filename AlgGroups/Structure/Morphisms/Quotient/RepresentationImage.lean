import AlgGroups.Structure.Kempf.RationalComodule
import AlgGroups.Structure.Morphisms.ReducedImage

/-! # Matrix coefficients on the closed image of a rational representation -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.SmoothQuotient

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable {W : Type u} [AddCommGroup W] [Module k W]

/-- The map onto the reduced image kills every element acting trivially.
All matrix coefficients of the representation come from this image. -/
theorem representation_image [FiniteDimensional k W]
    (ρ : Representation k (Pt A) W) (hρ : IsRational ρ) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (π : B →ₐc[k] A), Function.Surjective (pull π) ∧
      (∀ g, ρ g = 1 → pull π g = 1) ∧
      ∀ (ℓ : Module.Dual k W) (w : W), ∃ b : B, ∀ g, ℓ (ρ g w) = g.ofConv (π b) := by
  let b := Module.finBasis k W
  let B := GLHopf k (Fin (Module.finrank k W))
  obtain ⟨C,hC⟩ := exists_comodule_of_isRational hρ b
  let f := C.glBialgHom b
  have hf (g : Pt A) (i j : Fin (Module.finrank k W)) :
      g.ofConv (f (glX k _ i j)) = b.repr (ρ g (b j)) i := by
    rw [← hC,Comodule.glBialgHom_glX,eval_matrixCoeff_eq_toMatrix,LinearMap.toMatrix_apply]
    rfl
  let I := vanishingIdeal k B (pull f).range
  obtain ⟨π,hs,hπ⟩ := image_projection f
  let p := Bialgebra.Quotient.mkBialgHom (R := k) I
  refine ⟨B ⧸ I,inferInstance,inferInstance,inferInstance,inferInstance,π,hs,?_,?_⟩
  · intro g hg
    apply kPointsPullHom_mk_injective I
    rw [← MonoidHom.comp_apply,hπ,map_one]
    rw [← map_one (pull f)]
    apply (GLHopf.pointsEquiv k k _).injective
    apply Units.ext
    ext i j
    change g.ofConv (f (glX k _ i j)) = (1 : Pt A).ofConv (f (glX k _ i j))
    rw [hf,hf,hg,map_one]
  · intro ℓ w
    have hcoeff (g : Pt A) (i j : Fin (Module.finrank k W)) :
        g.ofConv (π (p (glX k _ i j))) = b.repr (ρ g (b j)) i := by
      change ((pull p).comp (pull π) g).ofConv _ = _
      rw [show (pull p).comp (pull π) = pull f from hπ]
      exact hf g i j
    refine ⟨∑ j, ∑ i, algebraMap k (B ⧸ I) (b.repr w j * ℓ (b i)) *
      p (glX k _ i j),fun g => ?_⟩
    have hc (t : k) : g.ofConv (π (algebraMap k (B ⧸ I) t)) = t := (pull π g).ofConv.commutes t
    simp only [map_sum,map_mul,hc,hcoeff]
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum,map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← b.sum_repr (ρ g (b j))]
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    ring

end AlgebraicGeometry.GroupScheme.SmoothQuotient
