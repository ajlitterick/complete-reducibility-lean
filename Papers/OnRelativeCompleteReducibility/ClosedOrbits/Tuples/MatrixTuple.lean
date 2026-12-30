import Papers.OnRelativeCompleteReducibility.Schemes.Morphisms.AffinePoints
import Papers.OnRelativeCompleteReducibility.Classical.SubflagStabilizer
import Papers.OnRelativeCompleteReducibility.ClosedOrbits.Tuples.TupleLimits

/-! # Generic tuples and the algebra of a linear representation -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

namespace MatrixTuple

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {n : ℕ} {I : Type*} {R : Type*} [CommSemiring R] [Algebra R k]
  {f : GLHopf k (Fin n) →ₐc[k] A}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {v : I → Points (Spec[k] A) (baseSpec k)}

/-- The matrix representation defined by a Hopf algebra map. -/
noncomputable def matrix (f : GLHopf k (Fin n) →ₐc[k] A) :
    Points (Spec[k] A) (baseSpec k) →* Matrix (Fin n) (Fin n) k :=
  (Units.coeHom _).comp (((GL.ofMatrix k).symm.toMonoidHom).comp (affinePoints f))

theorem matrix_apply (x : Points (Spec[k] A) (baseSpec k)) (u : Fin n → k) :
    (matrix f x).mulVec u = GL.act (affinePoints f x) u := by
  have he := GL.act_matrix ((GL.ofMatrix k).symm (affinePoints f x)) u
  rw [MulEquiv.apply_symm_apply] at he
  exact he.symm

variable (R) in
noncomputable def generated (f : GLHopf k (Fin n) →ₐc[k] A)
    (X : Set (Points (Spec[k] A) (baseSpec k))) : Subalgebra R (Matrix (Fin n) (Fin n) k) :=
  Algebra.adjoin R (matrix f '' X)

variable (R) in
/-- Definition 5.3(ii) in a specified representation. Equality over
any common coefficient semiring suffices for the parabolic tests. -/
def GenericFor (f : GLHopf k (Fin n) →ₐc[k] A)
    (H : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (v : I → Points (Spec[k] A) (baseSpec k)) : Prop :=
  generated R f (Set.range v) = generated R f (H : Set _)

theorem preserves_of_adjoin {m : Type} [Fintype m] [DecidableEq m]
    (W : Submodule k (m → k)) {X : Set (Matrix m m k)}
    (h : ∀ M ∈ X, ∀ u ∈ W, M.mulVec u ∈ W)
    {M : Matrix m m k} (hm : M ∈ Algebra.adjoin R X) :
    ∀ u ∈ W, M.mulVec u ∈ W := by
  induction hm using Algebra.adjoin_induction with
  | mem M hM => exact h M hM
  | algebraMap r =>
    intro u hu
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact W.smul_of_tower_mem _ hu
  | add M N _ _ hM hN =>
    intro u hu
    rw [Matrix.add_mulVec]
    exact W.add_mem (hM u hu) (hN u hu)
  | mul M N _ _ hM hN =>
    intro u hu
    rw [← Matrix.mulVec_mulVec]
    exact hM _ (hN u hu)

/-- Containment of associative algebras transfers containment in
every cocharacter parabolic in the reverse direction. -/
theorem subset_parabolic_of_le (hf : Function.Surjective f)
    {X Y : Set (Points (Spec[k] A) (baseSpec k))} (ha : generated R f Y ≤ generated R f X)
    (c : Cocharacter k (Spec[k] A)) (hx : X ⊆ dynamicParabolic k A c) :
    Y ⊆ dynamicParabolic k A c := by
  let P := dynamicParabolic k (GLHopf k (Fin n)) (cocharPush f c)
  have he : P.comap (affinePoints f) = dynamicParabolic k A c :=
    comap_affinePoints_parabolic f hf c
  rw [← he] at hx ⊢
  intro y hy
  change affinePoints f y ∈ P
  rw [← GL.flagStab_steps (show IsRParabolic k (GLHopf k (Fin n)) P from ⟨_, rfl⟩)]
  intro W hw
  apply GL.move_eq_of_mem
  have hm : matrix f y ∈ Algebra.adjoin R (matrix f '' X) :=
    ha (Algebra.subset_adjoin ⟨y, hy, rfl⟩)
  intro u hu
  rw [← matrix_apply]
  refine preserves_of_adjoin W ?_ hm u hu
  rintro _ ⟨x, h, rfl⟩ z hz
  rw [matrix_apply]
  exact hw.2.2 _ (hx h) z hz

theorem GenericFor.same_parabolics (hv : GenericFor R f H v) (hf : Function.Surjective f)
    (c : Cocharacter k (Spec[k] A)) :
    tupleSubgroup v ≤ dynamicParabolic k A c ↔ H ≤ dynamicParabolic k A c := by
  rw [tupleSubgroup, Subgroup.closure_le]
  exact ⟨subset_parabolic_of_le hf (le_of_eq hv.symm) c,
    subset_parabolic_of_le hf (le_of_eq hv) c⟩

end MatrixTuple

end AlgebraicGeometry.GroupScheme
