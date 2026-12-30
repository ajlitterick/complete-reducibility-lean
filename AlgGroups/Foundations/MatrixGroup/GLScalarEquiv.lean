import AlgGroups.Foundations.Linear

/-! # Scalar extension of the general linear group over commutative rings -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  (n : Type) [Fintype n] [DecidableEq n]

section Evaluation

variable {R n} {T : Type u} [CommRing T] [Algebra R T]

lemma matrix_entry (M : Matrix.GeneralLinearGroup n T) (i j : n) :
    ((GLHopf.pointsEquiv R T n).symm M).ofConv (glX R n i j) = M.val i j :=
  congrArg (fun N : Matrix.GeneralLinearGroup n T => N.val i j)
    ((GLHopf.pointsEquiv R T n).apply_symm_apply M)

end Evaluation

noncomputable def fromScalarAlg : GLHopf S n →ₐ[S] S ⊗[R] GLHopf R n :=
  ((GLHopf.pointsEquiv S _ n).symm
    (GLHopf.pointsEquiv R (S ⊗[R] GLHopf R n) n (toConv Algebra.TensorProduct.includeRight))).ofConv

lemma fromScalarAlg_glX (i j : n) :
    fromScalarAlg R S n (glX S n i j) = 1 ⊗ₜ[R] glX R n i j :=
  matrix_entry _ i j

/-- The universal invertible matrix extends with the same entries. -/
noncomputable def fromScalar : GLHopf S n →ₐc[S] S ⊗[R] GLHopf R n :=
  BialgHom.ofAlgHom (fromScalarAlg R S n)
    (by
      apply glHopf_algHom_ext S n
      intro i j
      change Coalgebra.counit (R := S) (fromScalarAlg R S n (glX S n i j)) =
        glCounit S n (glX S n i j)
      rw [fromScalarAlg_glX, TensorProduct.counit_tmul, glCounit_glX]
      change glCounit R n (glX R n i j) • (1 : S) = _
      rw [glCounit_glX]
      split <;> simp)
    (by
      apply glHopf_algHom_ext S n
      intro i j
      let f := fromScalarAlg R S n
      change (Algebra.TensorProduct.map f f) (glComul S n (glX S n i j)) =
        Coalgebra.comul (R := S) (fromScalarAlg R S n (glX S n i j))
      rw [fromScalarAlg_glX, TensorProduct.comul_tmul, glComul_glX, map_sum]
      have hc : Coalgebra.comul (R := R) (glX R n i j) =
          ∑ l, glX R n i l ⊗ₜ[R] glX R n l j := glComul_glX R n i j
      rw [hc,TensorProduct.tmul_sum,map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.TensorProduct.map_tmul]
      simp only [f,fromScalarAlg_glX]
      rfl)

lemma fromScalar_glX (i j : n) :
    fromScalar R S n (glX S n i j) = 1 ⊗ₜ[R] glX R n i j :=
  fromScalarAlg_glX R S n i j

theorem fromScalar_bijective : Function.Bijective (fromScalar R S n) := by
  let a := fromScalar R S n
  let b := ((GLHopf.pointsEquiv R (GLHopf S n) n).symm
    (GLHopf.pointsEquiv S _ n (toConv (AlgHom.id S _)))).ofConv
  let f : S ⊗[R] GLHopf R n →ₐ[S] GLHopf S n :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) b (fun _ _ => Commute.all _ _)
  have hb (i j : n) : b (glX R n i j) = glX S n i j := matrix_entry _ i j
  have hf (i j : n) : f (1 ⊗ₜ[R] glX R n i j) = glX S n i j := by
    simp only [f, Algebra.TensorProduct.lift_tmul, map_one, one_mul,hb]
  have ha (i j : n) : a (glX S n i j) = 1 ⊗ₜ[R] glX R n i j := fromScalar_glX R S n i j
  have hl : f.comp a.toAlgHom = AlgHom.id S _ := by
    apply glHopf_algHom_ext S n
    intro i j
    change f (a (glX S n i j)) = glX S n i j
    rw [ha,hf]
  have hr : a.toAlgHom.comp f = AlgHom.id S _ := by
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · apply glHopf_algHom_ext R n
      intro i j
      change a (f (1 ⊗ₜ[R] glX R n i j)) = 1 ⊗ₜ[R] glX R n i j
      rw [hf,ha]
  have hi : Function.LeftInverse f a := fun x => AlgHom.congr_fun hl x
  have hs : Function.RightInverse f a := fun x => AlgHom.congr_fun hr x
  exact ⟨hi.injective,hs.surjective⟩

noncomputable def scalarEquiv : GLHopf S n ≃ₐc[S] S ⊗[R] GLHopf R n :=
  BialgEquiv.ofBijective (fromScalar R S n) (fromScalar_bijective R S n)

lemma scalarEquiv_glX (i j : n) :
    scalarEquiv R S n (glX S n i j) = 1 ⊗ₜ[R] glX R n i j :=
  fromScalar_glX R S n i j

end AlgebraicGeometry.GroupScheme.«GL»
