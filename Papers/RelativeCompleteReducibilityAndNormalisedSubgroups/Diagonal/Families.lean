import AlgGroups.Foundations.SL2
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Embeddings
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.OddCentraliser

/-! # The multiplicative, additive and special linear parameter groups -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable {D : ClassicalForm k W}

/-- An additive parametrisation of the shear subgroup. -/
def shearHom (W : Type v) [AddCommGroup W] [Module k W] :
    Multiplicative k →* ((W × W) ≃ₗ[k] (W × W)) where
  toFun t := shear W t.toAdd
  map_one' := shear_zero
  map_mul' a b := shear_add a.toAdd b.toAdd

lemma shear_rational :
    IsRational (linear ((shearHom W).comp (Ga.pointsEquiv k k).toMonoidHom)) := by
  intro f z
  refine ⟨algebraMap k _ (f z) + GaHopf.X k * algebraMap k _ (f (z.1-z.2,z.1-z.2)), ?_⟩
  intro g
  change f (shear W (g.ofConv (GaHopf.X k)) z) = _
  have he (s : k) : shear W s z = z + s • (z.1-z.2,z.1-z.2) := rfl
  rw [he, map_add, map_smul, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
  rfl

lemma torus_rational (a : (W × W) ≃ₗ[k] X) :
    IsRational (linear ((torus a).comp (Gm.pointsEquiv k k).toMonoidHom)) := by
  apply rebase_rational a ((scale W).comp (Gm.pointsEquiv k k).toMonoidHom)
  intro f z
  refine ⟨LaurentPolynomial.T 1 * algebraMap k _ (f (z.1,0)) +
    LaurentPolynomial.T (-1) * algebraMap k _ (f (0,z.2)), ?_⟩
  intro g
  rw [map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
  let t := Gm.pointsEquiv k k g
  change f ((t:k) • z.1,(↑(t⁻¹):k) • z.2) =
    (t:k) * f (z.1,0) + (↑(t⁻¹):k) * f (0,z.2)
  have he : ((t:k) • z.1,(↑(t⁻¹):k) • z.2) =
      (t:k) • (z.1,0) + (↑(t⁻¹):k) • (0,z.2) := by simp
  rw [he, map_add, map_smul, map_smul]
  rfl

lemma sl_rational {hd : D.B.Nondegenerate} (F : Frame hd) :
    IsRational (linear (F.slAction.comp (SLHopf.pointsEquiv k k (Fin 2)).toMonoidHom)) := by
  apply rebase_rational F.e ((multiplicity W).comp (SLHopf.pointsEquiv k k (Fin 2)).toMonoidHom)
  intro f z
  refine ⟨SL2.coord k 0 0 * algebraMap k _ (f (z.1,0)) +
    SL2.coord k 0 1 * algebraMap k _ (f (z.2,0)) +
    (SL2.coord k 1 0 * algebraMap k _ (f (0,z.1)) +
    SL2.coord k 1 1 * algebraMap k _ (f (0,z.2))), ?_⟩
  intro g
  simp only [map_add, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  let m := (SLHopf.pointsEquiv k k (Fin 2) g).val
  change f (blocks (m 0 0) (m 0 1) (m 1 0) (m 1 1) z) =
    m 0 0 * f (z.1,0) + m 0 1 * f (z.2,0) + (m 1 0 * f (0,z.1) + m 1 1 * f (0,z.2))
  have he : blocks (m 0 0) (m 0 1) (m 1 0) (m 1 1) z =
      m 0 0 • (z.1,0) + m 0 1 • (z.2,0) + (m 1 0 • (0,z.1) + m 1 1 • (0,z.2)) := by
    simp [blocks]
  rw [he]
  simp only [map_add, map_smul, smul_eq_mul]

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
