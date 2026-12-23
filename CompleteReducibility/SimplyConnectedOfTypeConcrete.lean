/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.CitedSubgroupStructure
import AlgGroups.Structure.Tori.TorusIndependence
import AlgGroups.Structure.Classical.SymplecticType

/-!
# `Sp_{2n}°` satisfies `IsSimplyConnectedOfType` (type `C_n`)

`IsSimplyConnectedOfType` quantifies over every maximal torus; for `Sp°` the diagonal torus is
treated in `AlgGroups.Structure.Classical.SymplecticType`, and independence of the torus is
`AlgGroups.Structure.Tori.TorusIndependence` (conjugacy of maximal tori).
-/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme ClassicalRoots

universe u

namespace CompleteReducibility

variable (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ)

/-- **`Sp_{2n}°` is a simply connected group of type `C_n`** (`1 ≤ n`), for every maximal torus. -/
theorem isSimplyConnectedOfType_spConn (hn : 1 ≤ n) :
    IsSimplyConnectedOfType k (GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k)
      (SimpleDynkinType.C n) := by
  refine ⟨⟨inferInstance, isReductive_spConn k n, _, inferInstance, inferInstance,
    isMaxTorusIdeal_map_spTorusIdeal k n, isOfDynkinType_sp k n hn⟩, ?_⟩
  intro _ hred I _ _ hT
  have hT₀ := isMaxTorusIdeal_map_spTorusIdeal k n
  exact ⟨isOfDynkinType_of_model_of_maxTorus (Model.C n hn) hT₀ hT hred (spPsi k n)
      spPsi_image_rootSet,
    isSimplyConnected_of_model_of_maxTorus (Model.C n hn) hT₀ hT hred (spPsi k n)
      spPsi_image_rootSet span_coroot_PhiC⟩

end CompleteReducibility
