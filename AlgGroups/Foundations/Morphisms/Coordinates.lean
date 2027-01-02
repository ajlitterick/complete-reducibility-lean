import AlgGroups.Foundations.Hopf.AlgebraPoints
import AlgGroups.Foundations.Morphisms.QuotientPointIso
import AlgGroups.Foundations.IdentityComponent

/-! # Passing between affine group schemes and their coordinate algebras

A map of groups from Spec A to Spec B acts on functions from B to A.
Use `comorph` for functions, `ofBialgHom` for schemes and `pullOnPoints` for
algebra-valued points. The two round trips simplify without unfolding
the equivalence of categories.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section OverRing

variable {R A B T : Type u} [CommRing R] [CommRing A] [CommRing B]
  [HopfAlgebra R A] [HopfAlgebra R B] [CommRing T] [Algebra R T]

/-- Recover a group scheme morphism from its action on functions. -/
@[simp] theorem ofBialgHom_comorph (φ : Spec[R] A ⟶ Spec[R] B) [IsMonHom φ] :
    ofBialgHom (comorph φ) = φ := by
  ext1
  exact specMap_comorph φ

/-- Recover a map of Hopf algebras from its action on spectra. -/
@[simp] theorem comorph_ofBialgHom (f : B →ₐc[R] A) :
    comorph (ofBialgHom f) = f := by
  have h := Spec.map_injective (specMap_comorph (ofBialgHom f) |>.trans (ofBialgHom_left f))
  ext b
  exact congrArg (fun g => g.hom b) h

/-- Pulling back an algebra-valued point agrees with composing scheme morphisms. -/
theorem affinePointsEquiv_pullOnPoints (f : B →ₐc[R] A) (x : WithConv (A →ₐ[R] T)) :
    affinePointsEquiv (pullOnPoints T f x) =
      homPoints (ofBialgHom f) (Spec[R] T) (affinePointsEquiv x) := by
  ext1
  exact Spec.map_comp (CommRingCat.ofHom f.toAlgHom.toRingHom)
    (CommRingCat.ofHom x.ofConv.toRingHom)

/-- Test membership in a subgroup scheme directly on the corresponding algebra map. -/
theorem affinePointsEquiv_mem_pointsSubgroup_iff (I : Ideal A) [I.IsHopfIdeal R]
    (x : WithConv (A →ₐ[R] T)) :
    affinePointsEquiv x ∈ (ClosedSubgroupScheme.ofHopfIdeal R A I).pointsSubgroup (Spec[R] T) ↔
      KillsIdeal R A I x :=
  mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff R A I T x

end OverRing

section OverField

variable {k A B : Type u} [Field k] [CommRing A] [CommRing B]
  [HopfAlgebra k A] [HopfAlgebra k B]

/-- The field-based point map is the same map as the general ring-based one. -/
theorem pointsPullHom_eq_pullOnPoints (f : B →ₐc[k] A) (T : Type u) [CommRing T] [Algebra k T] :
    pointsPullHom f T = pullOnPoints T f := rfl

/-- On ground-field points use `T = k`. -/
theorem kPointsPullHom_eq_pullOnPoints (f : B →ₐc[k] A) :
    kPointsPullHom f = pullOnPoints k f := rfl

/-- Send the whole subgroup of algebra maps to the corresponding subgroup of scheme points. -/
theorem map_killSubgroup_affinePointsEquiv (I : Ideal A) [I.IsHopfIdeal k] :
    (killSubgroup (k := k) I).map (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom =
      (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) :=
  Subgroup.map_comap_eq_self_of_surjective
    (affinePointsEquiv (R := k) (A := A) (T := k)).surjective _

end OverField

end AlgebraicGeometry.GroupScheme
