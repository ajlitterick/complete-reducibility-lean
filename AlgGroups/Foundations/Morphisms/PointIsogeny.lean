/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.HopfPoints

/-! # Isogenies on field-valued points

These predicates concern the homomorphism on the specified points.
For conditions on the differential see `AlgGroups.Isogenies`.
-/

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]
  {B A' : Type u} [CommRing B] [HopfAlgebra k B] [CommRing A'] [HopfAlgebra k A']

/-- `f : B →ₐc[k] A'` (the comorphism of a homomorphism `Spec A' → Spec B`) is an
**isogeny** on `k`-points: the induced map on `k`-points is surjective with finite kernel. -/
def IsIsogeny (f : B →ₐc[k] A') : Prop :=
  Function.Surjective (kPointsPullHom f) ∧
    ((kPointsPullHom f).ker : Set (WithConv (A' →ₐ[k] k))).Finite

/-- A **central isogeny** on `k`-points is an isogeny on points with central
point kernel. Over a general field, surjectivity on rational points is an
extra requirement. Even over an algebraically closed field the point kernel
cannot detect an infinitesimal kernel. For example, a Frobenius endomorphism
bijective on points passes this test. For conditions on root spaces see
`IsCentralIsogenyData`. -/
def IsCentralIsogenyOnPoints (f : B →ₐc[k] A') : Prop :=
  IsIsogeny f ∧ (kPointsPullHom f).ker ≤ Subgroup.center (WithConv (A' →ₐ[k] k))

variable {f : B →ₐc[k] A'}

/-- Surjectivity on the specified field-valued points. -/
theorem IsIsogeny.surjective (h : IsIsogeny f) :
    Function.Surjective (kPointsPullHom f) := h.1

/-- Use this form of the finiteness hypothesis with `finite_kernel` in
`AlgGroups.Isogenies` over an algebraically closed field. -/
theorem IsIsogeny.finite_ker (h : IsIsogeny f) :
    Finite (kPointsPullHom f).ker := h.2.to_subtype

/-- Forget centrality of the point kernel. -/
theorem IsCentralIsogenyOnPoints.isIsogeny (h : IsCentralIsogenyOnPoints f) :
    IsIsogeny f := h.1

end AlgebraicGeometry.GroupScheme
