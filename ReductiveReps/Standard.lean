import AlgGroups.Foundations.MatrixGroup.StandardComodule
import AlgGroups.Foundations.Rational.Basic
import AlgGroups.Foundations.HopfPoints
import AlgGroups.Foundations.ComoduleRep

/-! # The standard representation attached to a morphism into GL

`stdComodule` records the coaction and `stdRep` its action on points.
`stdRep_eq_mulVec` gives the matrix formula and `isRational_stdRep` proves
rationality of the resulting action.
-/

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

section Std

variable [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {A B : Type u} [CommRing A]
  [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- The module `k^n` of `Spec A` given by a homomorphism `Spec A → GL_n`. -/
noncomputable abbrev stdRep (f : GLHopf k n →ₐc[k] A) : Representation k (WithConv (A →ₐ[k] k)) (n → k) :=
  (stdComodule f).rep

/-- Matrix entries of the standard action. The algebraic closure argument
is retained for compatibility with the original theorem. -/
lemma stdRep_apply {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
    {A : Type u} [CommRing A] [HopfAlgebra k A] (f : GLHopf k n →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) (v : n → k) (i : n) :
    stdRep f g v i = ∑ j, g.ofConv (f (glX k n i j)) * v j := by
  have h := LinearMap.toMatrix'_mulVec (stdRep f g) v
  rw [← h, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← stdComodule_toMatrix, LinearMap.toMatrix_eq_toMatrix']
  rfl

/-- The action through `GLHopf.pointsEquiv`. -/
lemma stdRep_eq_mulVec (f : GLHopf k n →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) (v : n → k) :
    stdRep f g v = (GLHopf.pointsEquiv k k n (kPointsPullHom f g) : Matrix n n k).mulVec v := by
  ext i
  rw [stdRep_apply]
  rfl

lemma stdRep_comp (f : GLHopf k n →ₐc[k] A) (h : A →ₐc[k] B) (g : WithConv (B →ₐ[k] k)) :
    stdRep (h.comp f) g = stdRep f (kPointsPullHom h g) := by
  refine LinearMap.ext fun v => ?_
  rw [stdRep_eq_mulVec, stdRep_eq_mulVec]
  rfl

lemma stdRep_id_pull (f : GLHopf k n →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) :
    stdRep (BialgHom.id k _) (kPointsPullHom f g) = stdRep f g := by
  refine LinearMap.ext fun v => ?_
  rw [stdRep_eq_mulVec, stdRep_eq_mulVec]
  rfl

lemma eq_one_of_stdRep_id {g : WithConv (GLHopf k n →ₐ[k] k)} (h : stdRep (BialgHom.id k _) g = 1) : g = 1 := by
  apply (GLHopf.pointsEquiv k k n).injective
  rw [map_one]
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  have := LinearMap.congr_fun h (Pi.single i 1)
  rw [stdRep_eq_mulVec] at this
  rw [Units.val_one, Matrix.one_mulVec]
  exact this

end Std

section Coefficients

variable [IsAlgClosed k] {R : Type u} [CommRing R] [HopfAlgebra k R]
  {n : Type} [Fintype n] [DecidableEq n]

/-- The matrix coefficient `g ↦ f (g v)` is a regular function. -/
lemma exists_matrixCoeff (σ : GLHopf k n →ₐc[k] R) (f : Module.Dual k (n → k)) (v : n → k) :
    ∃ F : R, ∀ g : WithConv (R →ₐ[k] k), g.ofConv F = f (stdRep σ g v) := by
  refine ⟨∑ i, ∑ j, (f (Pi.single i 1) * v j) • σ (glX k n i j), fun g => ?_⟩
  have h : stdRep σ g v = ∑ i, stdRep σ g v i • (Pi.single i (1 : k) : n → k) := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_smul, stdRep_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

end Coefficients

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

theorem isRational_stdRep [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] (σ : GLHopf k n →ₐc[k] A) : IsRational (stdRep σ) := fun f v => by
  obtain ⟨F, hF⟩ := exists_matrixCoeff σ f v
  exact ⟨F, fun g => (hF g).symm⟩

end AlgebraicGeometry.GroupScheme
