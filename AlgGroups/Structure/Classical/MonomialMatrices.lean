import Mathlib.LinearAlgebra.Matrix.Permutation
import AlgGroups.Structure.Dynamic.DynamicScheme

/-!
# Diagonal cocharacters and monomial matrices

Over a commutative ring, negation sends each integral weight to its
negative. Over a nontrivial ring a monomial matrix lies in the dynamic
parabolic if and only if its permutation preserves all weights. It
then lies in the Levi as well.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

/-- Negating a diagonal cocharacter negates its weights. The calculation
inside `GL.mem_dynamicLevi_cocharOfWeights_iff` can be made directly on
coordinate rings, using the generators of the GL Hopf algebra. -/
theorem GL.neg_cocharOfWeights (R : Type u) [CommRing R] (w : n → ℤ) :
    (GL.cocharOfWeights R w).neg = GL.cocharOfWeights R (-w) := by
  have he : (GmHopf.powAlgHom R (-1)).comp (GLHopf.cocharBialgHom R w).toAlgHom =
      (GLHopf.cocharBialgHom R (-w)).toAlgHom := by
    apply glHopf_algHom_ext R n
    intro i j
    change GmHopf.powAlgHom R (-1) (GLHopf.cocharBialgHom R w (glX R n i j)) =
      GLHopf.cocharBialgHom R (-w) (glX R n i j)
    rw [GLHopf.cocharBialgHom_glX, GLHopf.cocharBialgHom_glX]
    split
    · exact powAlgHom_neg_one_single R (w i) 1
    · exact map_zero _
  apply Cocharacter.ext
  ext1
  change Spec.map (CommRingCat.ofHom (GmHopf.powAlgHom R (-1)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (GLHopf.cocharBialgHom R w).toAlgHom.toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : GLHopf R n →ₐ[R] GmHopf R =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) he

/-- A monomial matrix with unit entry d i at (i, σ i). -/
noncomputable def GL.monomialMatrix (d : n → Rˣ) (σ : Equiv.Perm n) :
    Matrix.GeneralLinearGroup n R :=
  Matrix.GeneralLinearGroup.diagonal d * (Matrix.permMatrixHom (n := n) (R := R)).toHomUnits σ⁻¹

theorem GL.monomialMatrix_apply (d : n → Rˣ) (σ : Equiv.Perm n) (i j : n) :
    (GL.monomialMatrix d σ).val i j = if σ i = j then (d i : R) else 0 := by
  change (Matrix.diagonal (fun l => (d l : R)) * (σ⁻¹)⁻¹.permMatrix R) i j = _
  rw [Matrix.diagonal_mul, inv_inv]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

variable [Nontrivial R]

/-- On a monomial matrix the weak weight inequalities for P force equalities,
since permuting the indices preserves the sum of all weights. -/
theorem GL.monomial_mem_dynamicParabolic_iff (w : n → ℤ) (d : n → Rˣ) (σ : Equiv.Perm n) :
    GL.ofMatrix R (GL.monomialMatrix d σ) ∈
      dynamicParabolic R (GLHopf R n) (GL.cocharOfWeights R w) ↔ ∀ i, w (σ i) = w i := by
  rw [GL.mem_dynamicParabolic_cocharOfWeights_iff]
  constructor
  · intro h
    have hle : ∀ i ∈ Finset.univ, w (σ i) ≤ w i := by
      intro i _
      by_contra! hlt
      exact (d i).ne_zero (by simpa only [GL.monomialMatrix_apply, ite_true] using h i (σ i) hlt)
    exact fun i => (Finset.sum_eq_sum_iff_of_le hle).mp (Equiv.sum_comp σ w) i (Finset.mem_univ i)
  · intro h i j hij
    rw [GL.monomialMatrix_apply, ite_eq_right]
    rintro rfl
    exact hij.ne (h i).symm

theorem GL.monomial_mem_dynamicLevi_iff (w : n → ℤ) (d : n → Rˣ) (σ : Equiv.Perm n) :
    GL.ofMatrix R (GL.monomialMatrix d σ) ∈
      dynamicLevi R (GLHopf R n) (GL.cocharOfWeights R w) ↔ ∀ i, w (σ i) = w i := by
  rw [← dynamicParabolic_inter_neg, Subgroup.mem_inf, GL.neg_cocharOfWeights]
  simp only [GL.monomial_mem_dynamicParabolic_iff, Pi.neg_apply, neg_inj, and_self]

/-- At any algebra-valued point of the multiplicative group, a weight
cocharacter is diagonal, including over finite base fields. -/
theorem GL.matrix_cocharOfWeights {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {n : Type} [Fintype n] [DecidableEq n] (f : GmHopf R →ₐ[R] S) (w : n → ℤ) :
    (GLHopf.pointsEquiv R S n (WithConv.toConv (f.comp (cocharAlg R (GL.cocharOfWeights R w))))).val =
      Matrix.diagonal fun i => f (LaurentPolynomial.T (w i)) := by
  have he : cocharAlg R (GL.cocharOfWeights R w) = (GLHopf.cocharBialgHom R w).toAlgHom := by
    apply WithConv.toConv_injective
    apply (Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).injective
    rw [mapMulEquiv_cocharAlg]
    rfl
  rw [he]
  ext i j
  change f (GLHopf.cocharBialgHom R w (glX R n i j)) = _
  rw [GLHopf.cocharBialgHom_glX]
  by_cases h : i = j <;> simp [h]

end AlgebraicGeometry.GroupScheme
