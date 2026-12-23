/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Radical.DerivedSemisimple

/-!
# The derived group of a group of Dynkin type `t` is semisimple of type `t`

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)` and of Dynkin type
`t` at `T` (`IsOfDynkinType`), and let `T' ≤ T` be a maximal torus of `G₁ = [G, G] =
Spec (A ⧸ derivedIdeal k A)`. Then `G₁` is semisimple at `T'` (`isSemisimpleGroup_derived`) and of
Dynkin type `t` at `T'` (`isOfDynkinType_derived`): restriction `X(T) → X(T')` maps the roots of
`G` bijectively onto those of `G₁`, compatibly with coroots, so a base of `Φ(G, T)` restricts to a
base of `Φ(G₁, T')` with the same Cartan matrix (`SubBaseData` with every root kept).

This is the step that removes a central torus: for `G = G₂ × 𝔾ₘ`, `G₁ = G₂` is semisimple, so rank
bounds and simple connectedness (`isSimplyConnected_of_isUnit_det`) are applied to `G₁`, not `G`.

Main results: `isOfDynkinType_derived`, `exists_derived_isSemisimple_isOfDynkinType`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- **The derived group has the same Dynkin type.** If `G` is of type `t` at `T` and `T' ≤ T` is
a maximal torus of `[G, G]`, then `[G, G]` is of type `t` at `T'`. -/
theorem isOfDynkinType_derived (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    (I' : Ideal (A ⧸ derivedIdeal k A)) [I'.IsHopfIdeal k] [IsDomain ((A ⧸ derivedIdeal k A) ⧸ I')]
    (hT' : IsMaxTorusIdeal k (A ⧸ derivedIdeal k A) I')
    (hle : I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I')
    {t : SimpleDynkinType} (hG : IsOfDynkinType I hred hT t) :
    IsOfDynkinType I' (isReductive_derivedSubgroup hred) hT' t := by
  classical
  have : Algebra.FiniteType k (A ⧸ derivedIdeal k A) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  have : Finite (rootSet I' hT'.isTorus) := finite_rootSet_subtype I' hT'
  obtain ⟨b, e, he⟩ := hG
  have hredB := isReductive_derivedSubgroup hred
  let res := derivedCharRes I I' hle
  have hbij := derivedCharRes_bijOn_rootSet I hred hT I' hT' hle
  let H : SubBaseData (P' := reductiveRootDatum I' hredB hT') b (fun s : b.support => s)
      (fun _ => True) res :=
    { pair_eq := fun _ _ => rfl
      pair_eq' := fun _ _ => rfl
      injε := fun _ _ h => h
      simple := fun _ => trivial
      coeff := fun _ _ j hj => absurd ⟨j, rfl⟩ hj
      maps_root := fun i _ => ⟨⟨_, hbij.mapsTo i.2⟩, rfl⟩
      surjective := fun i' => by
        obtain ⟨ν, hν, hνe⟩ := hbij.surjOn i'.2
        exact ⟨⟨ν, hν⟩, trivial, hνe⟩
      coroot_comp_res := fun i _ i' h => by
        ext x
        have h1 := derivedCharRes_coroot_eq I hred hT I' hT' hle i.2 x
        have hβ' : derivedCharRes I I' hle i.1 = i'.1 := h
        show (weylRootDatum I' hredB hT').coroot i'.1 (derivedCharRes I I' hle x) =
          (weylRootDatum I hred hT).coroot i.1 x
        rw [← hβ', h1]
      res_surjective := derivedCharRes_surjective I hT.isTorus I' hT'.isTorus hle }
  refine ⟨H.subBase, e.trans H.subBaseEquiv, ?_⟩
  ext s u
  rw [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.trans_apply, H.cartanMatrix_subBase, ← he,
    Matrix.submatrix_apply]

/-- **`G₁ = [G, G]` is semisimple of type `t`.** For `G` of type `t` at `T`, there is a maximal
torus `T' ≤ T` of `[G, G]` at which `[G, G]` is semisimple and of type `t`. -/
theorem exists_derived_isSemisimple_isOfDynkinType (I : Ideal A) [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] (hred : IsReductive k (Spec[k] A))
    (hT : IsMaxTorusIdeal k A I) {t : SimpleDynkinType} (hG : IsOfDynkinType I hred hT t) :
    ∃ (I' : Ideal (A ⧸ derivedIdeal k A)) (_ : I'.IsHopfIdeal k)
      (_ : IsDomain ((A ⧸ derivedIdeal k A) ⧸ I'))
      (hT' : IsMaxTorusIdeal k (A ⧸ derivedIdeal k A) I'),
      I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I' ∧
      IsSemisimpleGroup I' (isReductive_derivedSubgroup hred) hT' ∧
      IsOfDynkinType I' (isReductive_derivedSubgroup hred) hT' t := by
  have : Algebra.FiniteType k (A ⧸ derivedIdeal k A) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  obtain ⟨I', hT', hle⟩ := exists_maxTorus_derived_le I hT
  have := hT'.isHopfIdeal
  have := hT'.isDomain
  exact ⟨I', inferInstance, inferInstance, hT', hle,
    isSemisimpleGroup_derived I hred hT I' _ hT' hle,
    isOfDynkinType_derived I hred hT I' hT' hle hG⟩

end GroupScheme
end AlgebraicGeometry
