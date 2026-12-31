import AlgGroups.Structure.Rationality.DefinedMap
import AlgGroups.Structure.Rationality.ScalarQuotient

/-! # Closed immersions defined over the ground field

The point and cocharacter tests for rationality can be checked after
application of a ground-field closed immersion.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k A D : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [CommRing D] [HopfAlgebra F D]
local notation:max "Geo" R:max => (k ⊗[F] R)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable (k) in
/-- Base change of the coordinate map of an F-morphism. -/
noncomputable def extendMap (f : A →ₐc[F] D) : Geo A →ₐc[k] Geo D :=
  Bialgebra.TensorProduct.map (BialgHom.id k k) f

theorem extendMap_tmul (f : A →ₐc[F] D) (x : k) (a : A) :
    extendMap k f (x ⊗ₜ[F] a) = x ⊗ₜ[F] f a := by
  rw [extendMap, Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply]

theorem defined_extendMap (f : A →ₐc[F] D) : DefinedMap F (extendMap k f) :=
  fun a => ⟨f a, extendMap_tmul f _ a⟩

variable (F) in
/-- The coordinate description of a closed immersion over F. -/
structure GroundImmersion (j : Geo A →ₐc[k] Geo D) : Prop where
  defined : DefinedMap F j
  surj : Function.Surjective j
  lift : ∀ d : D, ∃ a : A, j (1 ⊗ₜ[F] a) = 1 ⊗ₜ[F] d

theorem groundImmersion_extendMap {f : A →ₐc[F] D} (hf : Function.Surjective f) :
    GroundImmersion F (extendMap k f) := by
  refine ⟨defined_extendMap _, ?_, ?_⟩
  · intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | tmul x d =>
      obtain ⟨a,rfl⟩ := hf d
      exact ⟨_,extendMap_tmul f x a⟩
  · intro d
    obtain ⟨a,rfl⟩ := hf d
    exact ⟨a, extendMap_tmul f 1 a⟩

variable {j : (k ⊗[F] A) →ₐc[k] (k ⊗[F] D)}

theorem GroundImmersion.point (hj : GroundImmersion F j) {x : Pt (Geo D)}
    (hx : Spec.mapMulEquiv (pull j x) ∈ rationalPoints F k A) :
    Spec.mapMulEquiv x ∈ rationalPoints F k D := by
  apply (mapMulEquiv_mem_rationalPoints_iff _).mpr
  intro d
  obtain ⟨a, ha⟩ := hj.lift d
  rw [← ha]
  exact (mapMulEquiv_mem_rationalPoints_iff _).mp hx a

theorem GroundImmersion.cochar (hj : GroundImmersion F j) {c : Cocharacter k (Spec[k] (Geo D))}
    (hc : RationalCochar (A₀ := A) (k := k) F (cocharPush j c)) : RationalCochar F c := by
  obtain ⟨d,hd⟩ := hc
  apply WeightFiltration.exists_cocharExt_eq_of_coeff
  intro y n
  obtain ⟨a,ha⟩ := hj.lift y
  rw [← ha, ← cocharAlg_cocharPush, ← hd, cocharAlg_cocharExt_one_tmul, laurentMap_coeff]
  exact ⟨_,rfl⟩

variable [IsAlgClosed k]

theorem GroundImmersion.lift_cochar (hj : GroundImmersion F j) {c : Cocharacter k (Spec[k] (Geo A))}
    (hc : ∀ t, cocharEval c t ∈ (pull j).range) :
    ∃ d : Cocharacter k (Spec[k] (Geo D)), cocharPush j d = c := by
  apply exists_cocharPush_of_ker j hj.surj rfl
  apply (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr
  intro t a ha
  obtain ⟨x,he⟩ := hc t
  change j a = 0 at ha
  rw [← he]
  change x.ofConv (j a) = 0
  rw [ha, map_zero]

end AlgebraicGeometry.GroupScheme
