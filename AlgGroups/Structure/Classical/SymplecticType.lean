/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.SymplecticRoots
import AlgGroups.Structure.Classical.SymplecticReductive

/-!
# `Sp_{2n}°` has Dynkin type `C_n` and is simply connected

For `1 ≤ n`, with `T` the diagonal torus: `(Sp°, T)` has type `SimpleDynkinType.C n`
(`isOfDynkinType_sp`) and `Sp°` is simply connected (`isSimplyConnected_sp`).
-/

universe u

namespace AlgebraicGeometry
namespace GroupScheme

open ClassicalForms ClassicalRoots

variable (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ)

theorem isOfDynkinType_sp (hn : 1 ≤ n) :
    IsOfDynkinType ((spTorusIdeal.{u} k n).map (Ideal.Quotient.mk (spConnIdeal (Fin n) k)))
      (isReductive_spConn k n) (isMaxTorusIdeal_map_spTorusIdeal k n) (SimpleDynkinType.C n) :=
  isOfDynkinType_C_of_rootSet _ _ _ hn (spPsi k n) spPsi_image_rootSet

theorem isSimplyConnected_sp (hn : 1 ≤ n) :
    IsSimplyConnected ((spTorusIdeal.{u} k n).map (Ideal.Quotient.mk (spConnIdeal (Fin n) k)))
      (isReductive_spConn k n) (isMaxTorusIdeal_map_spTorusIdeal k n) :=
  isSimplyConnected_C_of_rootSet _ _ _ hn (spPsi k n) spPsi_image_rootSet

end GroupScheme
end AlgebraicGeometry
