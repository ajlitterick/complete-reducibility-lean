import AlgGroups.Foundations.MatrixGroup.GLScalarEquiv

/-! # Evaluation and change of coefficients for equations on GL -/

open Matrix AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open scoped TensorProduct

universe u

namespace WeightedDescent

variable {n : Type} [Fintype n] [DecidableEq n]
    {F : Type u} [Field F]
    {R T : Type u} [CommRing R] [Algebra F R] [CommRing T] [Algebra F T]

/-- Evaluation of functions on GL at a matrix over any F-algebra. -/
noncomputable abbrev evaluation (F : Type u) [Field F] [Algebra F R] (g : GL n R) :
    GLHopf F n →ₐ[F] R := ((GLHopf.pointsEquiv F R n).symm g).ofConv

lemma eval_entry (g : GL n R) (i j : n) : evaluation F g (glX F n i j) = g.val i j :=
  GL.matrix_entry _ _ _

lemma eval_map (f : R →ₐ[F] T) (g : GL n R) :
    evaluation F (GeneralLinearGroup.map f.toRingHom g) = f.comp (evaluation F g) := by
  apply glHopf_algHom_ext
  intro i j
  rw [AlgHom.comp_apply,eval_entry,eval_entry]
  rfl

/-- Common zeros in GL. The set of equations can be infinite. -/
def zeros (P : Set (GLHopf F n)) (R : Type u) [CommRing R] [Algebra F R] : Set (GL n R) :=
  {g | ∀ a ∈ P, evaluation F g a = 0}

variable {P : Set (GLHopf F n)}

lemma zeros_map (f : R →ₐ[F] T) {g : GL n R} (h : g ∈ zeros P R) :
    GeneralLinearGroup.map f.toRingHom g ∈ zeros P T := by
  intro a ha
  rw [eval_map,AlgHom.comp_apply,h a ha,map_zero]

theorem zeros_map_iff (f : R →ₐ[F] T) (hi : Function.Injective f) (g : GL n R) :
    GeneralLinearGroup.map f.toRingHom g ∈ zeros P T ↔ g ∈ zeros P R := by
  refine ⟨fun h a ha => hi ?_,zeros_map f⟩
  have := h a ha
  rw [eval_map,AlgHom.comp_apply] at this
  exact this.trans (map_zero f).symm

end WeightedDescent
