/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.OrthogonalMaxTorus
import AlgGroups.Structure.Classical.OrthogonalReductiveChar2
import AlgGroups.Structure.MatrixGroup.RootDatumOfModel

/-!
# `SO_{2n}` has Dynkin type `D_n` and `SO_{2n+1}` has type `B_n`

With `T` the diagonal torus: `(SO_{2n}, T)` has type `SimpleDynkinType.D n` for `4 ≤ n`
(`isOfDynkinType_soD`), and `(SO_{2n+1}, T)` has type `SimpleDynkinType.B n` for `1 ≤ n`
in every characteristic (`isOfDynkinType_soB`).
-/

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace Orth

open ClassicalForms ClassicalRoots

variable (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ)

instance isDomain_quotient_torusIdealD :
    IsDomain ((GLHopf k (Fin n ⊕ Fin n) ⧸ soD k n) ⧸ torusIdealD k n) :=
  (isTorusIdeal_map_orthTorusD k n).isDomain

instance isDomain_quotient_torusIdealB :
    IsDomain ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ soB k n) ⧸ torusIdealB k n) :=
  (isTorusIdeal_map_orthTorusB k n).isDomain

theorem isOfDynkinType_soD (hn : 4 ≤ n) :
    IsOfDynkinType (torusIdealD k n) (isReductive_soD' n (by omega))
      (isMaxTorusIdeal_torusIdealD k n) (SimpleDynkinType.D n) :=
  isOfDynkinType_D_of_rootSet _ _ _ hn (charEquivD k n) image_rootSet_qD

theorem isOfDynkinType_soB (hn : 1 ≤ n) :
    IsOfDynkinType (torusIdealB k n) (isReductive_soB_all n)
      (isMaxTorusIdeal_torusIdealB k n) (SimpleDynkinType.B n) :=
  isOfDynkinType_B_of_rootSet _ _ _ hn (charEquivB k n) image_rootSet_qB

end Orth
end GroupScheme
end AlgebraicGeometry
