import AlgGroups.Structure.Morphisms.ReducedImage
import CompleteReducibility.Relative.Actors

/-! # The image of the acting group in a relative conjugacy test -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

/-- Use all of f(K) in Definition 1, then pass to f(K°) for the test. -/
theorem image_actor [_root_.IsReduced A] (hB : IsReductive k (Spec[k] B))
    (g : B →ₐc[k] A) (H : Subgroup (Pt B)) :
    IsRelativelyGCompletelyReducible k B
      (ClosedSubgroupScheme.ofHopfIdeal k B (vanishingIdeal k B (pull g).range))
      (H.map ((Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom)) ↔
    ConjugacyTest ((V (identityComponentIdeal k A)).map (pull g)) H := by
  let R := vanishingIdeal k B (pull g).range
  let I := identityComponentIdeal k A
  let J := identityComponentIdeal k (B ⧸ R)
  obtain ⟨q,hs,he⟩ := image_projection g
  have eq : V J = (V I).map (pull q) := component_image_eq q hs
  have := (comap_mk_hopfIdeal_properties (k := k) R J).1
  refine (component_actor R _).trans ((actor_test hB _ H).trans ?_)
  rw [comap_points R J,eq,Subgroup.map_map,he]

end AlgebraicGeometry.GroupScheme
