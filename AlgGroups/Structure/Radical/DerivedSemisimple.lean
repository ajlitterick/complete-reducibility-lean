/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Levi.LeviComponentType
import AlgGroups.Structure.Cited.CitedIsogeny
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# The derived group of a connected reductive group is semisimple

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)`, and let
`T' = Spec ((A ⧸ D) ⧸ I') ≤ T` be a maximal torus of the derived group `[G, G] = Spec (A ⧸ D)`
(`D = derivedIdeal k A`). Then `[G, G]` is semisimple at `T'` (`IsSemisimpleGroup`): a character
of `T'` orthogonal to every coroot of `([G, G], T')` is trivial.

Proof: `X(T') ⧸ ℤΦ'` is finite (`derived_centre_divisibility`), so a multiple `n • x` (`n > 0`) of
such a character lies in the root span; it lies in the kernel of the canonical form
`∑_α ⟨-, α^∨⟩ ⟨-, α^∨⟩`, which meets the root span trivially (Mathlib's
`RootPairing.disjoint_rootSpan_ker_rootForm`); and `X(T')` is torsion-free.

Main results: `isSemisimpleGroup_derived`, and `isSemisimpleGroup_levi_derived` for
`K = [L, L]`, `L = A ⧸ dynamicLeviIdeal k A c` (the shape produced by
`exists_levi_derived_simpleFactorType`).
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- **The derived group of a connected reductive group is semisimple** (at a maximal torus `T'`
of `[G, G]` contained in the maximal torus `T` of `G`). -/
theorem isSemisimpleGroup_derived (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    [Algebra.FiniteType k (A ⧸ derivedIdeal k A)] [IsDomain (A ⧸ derivedIdeal k A)]
    (I' : Ideal (A ⧸ derivedIdeal k A)) [I'.IsHopfIdeal k] [IsDomain ((A ⧸ derivedIdeal k A) ⧸ I')]
    (hred' : IsReductive k (Spec[k] (A ⧸ derivedIdeal k A)))
    (hT' : IsMaxTorusIdeal k (A ⧸ derivedIdeal k A) I')
    (hle : I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I') :
    IsSemisimpleGroup I' hred' hT' := by
  classical
  intro x hx
  obtain ⟨hfin, -⟩ := derived_centre_divisibility I hred hT I' hT' hle
  have : Finite (rootSet I' hT'.isTorus) := finite_rootSet_subtype I' hT'
  have : Fintype (rootSet I' hT'.isTorus) := Fintype.ofFinite _
  have : Module.Free ℤ (CharLattice k I') := free_charLattice I' hT'.isTorus
  set P := reductiveRootDatum I' hred' hT'
  -- a positive multiple of `x` lies in the root lattice
  have hord : IsOfFinAddOrder
      (QuotientAddGroup.mk x : CharLattice k I' ⧸ rootSpanSubgroup I' hT'.isTorus) :=
    isOfFinAddOrder_of_finite _
  set n := addOrderOf
    (QuotientAddGroup.mk x : CharLattice k I' ⧸ rootSpanSubgroup I' hT'.isTorus)
  have hn : 0 < n := hord.addOrderOf_pos
  have hnx : n • x ∈ rootSpanSubgroup I' hT'.isTorus := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  rw [rootSpanSubgroup_eq_rootDatum_rootSpan I' hred' hT'] at hnx
  -- it is in the kernel of the root form
  have hker : n • x ∈ LinearMap.ker P.RootForm := by
    rw [LinearMap.mem_ker]
    ext z
    rw [RootPairing.rootForm_apply_apply]
    simp only [map_nsmul, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : P.coroot' i x = 0 := hx i
    simp [h0]
  have h0 : n • x = 0 :=
    (Submodule.disjoint_def.1 P.disjoint_rootSpan_ker_rootForm) _ hnx hker
  have h1 : (n : ℤ) • x = 0 := by rw [natCast_zsmul]; exact h0
  exact (smul_eq_zero.mp h1).resolve_left (by exact_mod_cast hn.ne')

/-- **The derived group `K = [L, L]` of a Levi subgroup `L = L_G(c)` is semisimple** at a maximal
torus `T'` of `K` contained in the image of `T` (the data produced by
`exists_levi_derived_simpleFactorType`). -/
theorem isSemisimpleGroup_levi_derived (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
    [Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
      derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))]
    [IsDomain ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))]
    (hred' : IsReductive k (Spec[k] ((A ⧸ dynamicLeviIdeal k A c) ⧸
      derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))))
    (I' : Ideal ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
    [I'.IsHopfIdeal k] [IsDomain (((A ⧸ dynamicLeviIdeal k A c) ⧸
      derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) ⧸ I')]
    (hT' : IsMaxTorusIdeal k ((A ⧸ dynamicLeviIdeal k A c) ⧸
      derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) I')
    (hle : Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I ≤
      Ideal.comap (Ideal.Quotient.mk (derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))) I') :
    IsSemisimpleGroup I' hred' hT' := by
  obtain ⟨hdomC, hredC⟩ := isReductive_dynamicLevi hred c
  have : Algebra.FiniteType k (A ⧸ dynamicLeviIdeal k A c) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hCI : dynamicLeviIdeal k A c ≤ I :=
    (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hT).2 hc
  have hIH : IsMaxTorusIdeal k (A ⧸ dynamicLeviIdeal k A c)
      (Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I) := hT.map_mk _ hCI
  have := hIH.isHopfIdeal
  have := hIH.isDomain
  exact isSemisimpleGroup_derived _ hredC hIH I' hred' hT' hle

end GroupScheme
end AlgebraicGeometry
