/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.CitedSubgroupStructure
import AlgGroups.Structure.Radical.DerivedGroupType
import AlgGroups.Structure.RootDatum.SimplyConnectedDetOne
import AlgGroups.Structure.Tori.TorusIndependenceSemisimple

/-!
# The derived group of a group of type `G₂`, `F₄` or `E₈` is simply connected of that type

Let `G = Spec A` be connected reductive of Dynkin type `t` (`IsConnectedReductiveOfType`). Then
`[G, G] = Spec (A ⧸ derivedIdeal k A)` is semisimple of type `t` at some maximal torus
(`exists_derived_isSemisimple_isOfDynkinType`), hence at every maximal torus
(`isSemisimpleGroup_of_maxTorus`, `isOfDynkinType_of_maxTorus`). If the Cartan matrix of `t` is
unimodular (`t ∈ {G₂, F₄, E₈}`), every semisimple group of type `t` is simply connected
(`isSimplyConnected_of_isUnit_det`), so `[G, G]` satisfies `IsSimplyConnectedOfType`.

Main results: `isSimplyConnectedOfType_derived_of_isUnit_det` and its instances
`isSimplyConnectedOfType_derived_G2`, `_F4`, `_E8`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **The derived group of a group of type `t` with unimodular Cartan matrix is simply connected of
type `t`.** -/
theorem isSimplyConnectedOfType_derived_of_isUnit_det {t : SimpleDynkinType}
    (hdet : IsUnit t.cartanMatrix.det) (hA : IsConnectedReductiveOfType k A t) :
    IsSimplyConnectedOfType k (A ⧸ derivedIdeal k A) t := by
  obtain ⟨_, hred, I, _, _, hT, ht⟩ := hA
  obtain ⟨I', _, _, hT', -, hss', ht'⟩ := exists_derived_isSemisimple_isOfDynkinType I hred hT ht
  refine ⟨⟨inferInstance, isReductive_derivedSubgroup hred, I', ‹_›, ‹_›, hT', ht'⟩, ?_⟩
  intro _ hred'' J _ _ hJ
  have hss'' := isSemisimpleGroup_of_maxTorus hred'' hT' hJ hss'
  have ht'' := isOfDynkinType_of_maxTorus hred'' hT' hJ ht'
  exact ⟨ht'', isSimplyConnected_of_isUnit_det J hred'' hJ hss'' ht'' hdet⟩

/-- **`[G, G]` is simply connected of type `G₂`** for `G` connected reductive of type `G₂`. -/
theorem isSimplyConnectedOfType_derived_G2 (hA : IsConnectedReductiveOfType k A .G2) :
    IsSimplyConnectedOfType k (A ⧸ derivedIdeal k A) .G2 :=
  isSimplyConnectedOfType_derived_of_isUnit_det SimpleDynkinType.isUnit_det_cartanMatrixG2 hA

/-- **`[G, G]` is simply connected of type `F₄`** for `G` connected reductive of type `F₄`. -/
theorem isSimplyConnectedOfType_derived_F4 (hA : IsConnectedReductiveOfType k A .F4) :
    IsSimplyConnectedOfType k (A ⧸ derivedIdeal k A) .F4 :=
  isSimplyConnectedOfType_derived_of_isUnit_det SimpleDynkinType.isUnit_det_cartanMatrixF4 hA

/-- **`[G, G]` is simply connected of type `E₈`** for `G` connected reductive of type `E₈`. -/
theorem isSimplyConnectedOfType_derived_E8 (hA : IsConnectedReductiveOfType k A .E8) :
    IsSimplyConnectedOfType k (A ⧸ derivedIdeal k A) .E8 :=
  isSimplyConnectedOfType_derived_of_isUnit_det SimpleDynkinType.isUnit_det_cartanMatrixE8 hA

end GroupScheme
end AlgebraicGeometry
