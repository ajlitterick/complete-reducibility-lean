import CompleteReducibility.ReductivePair
import CompleteReducibility.NormalSubgroupCR
import AlgGroups.Structure.CentralizerE
import AlgGroups.Structure.Radical
import AlgGroups.Structure.Lie.FixedUnipotent
import AlgGroups.Foundations.IdentityComponent

/-!
# Reductivity of the centraliser of a `G`-completely reducible subgroup

* `isReductive_centralizerIdentity_of_isGCompletelyReducible`: for `G` reductive (possibly
  disconnected) and `J ≤ G(k)` `G`-completely reducible, `C_G(J)°` is reductive. Derived
  from the two cited results
  `CentralizerGCROfGCR` (Bate–Martin–Röhrle, Invent. Math. 161 (2005), Cor. 3.17: `C_G(H)` is
  `G`-cr) and `IdentityComponentReductiveOfGCR` (ibid., §2.4: a `G`-cr subgroup has reductive
  identity component), applied to Zariski closures.
* `isReductive_centralizerIdentity_of_cited`: the closed-subgroup form (formerly the cited
  hypothesis `CentralizerIdentityReductiveOfGCR`).
* `lieCentralizerRed_eq_lieCentralizerIdentity`: `Lie(C_G(J)_red) = Lie(C_G(J)°)`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]

/-- **`C_G(J)°` is reductive for `G`-completely reducible `J`** (modulo the cited
`CentralizerGCROfGCR` and `IdentityComponentReductiveOfGCR`). If `G` is reductive, possibly
disconnected, and `J ≤ G(k)` is `G`-completely reducible, then `C_G(J)°` is reductive:
the closure of `J` is `G`-cr,
so its centraliser `C_G(J)` is `G`-cr (BMR 2005, Cor. 3.17), hence `C_G(J)°` is reductive
(BMR 2005, §2.4). -/
theorem isReductive_centralizerIdentity_of_isGCompletelyReducible
    (hCent : CentralizerGCROfGCR k A) (hId : IdentityComponentReductiveOfGCR k A)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (J : Subgroup (WithConv (A →ₐ[k] k)))
    (hJ : IsGCompletelyReducible k A
      (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsReductive k ((Spec ↧(A ⧸ centralizerIdentityIdeal k A
      (J : Set (WithConv (A →ₐ[k] k))))).asOver (Spec ↧k)) := by
  let C := Subgroup.centralizer (J : Set (WithConv (A →ₐ[k] k)))
  have hC : IsGCompletelyReducible k A
      (C.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
    have h := hCent hred (vanishingIdeal k A J) ((isGCompletelyReducible_map_iff_closure J).mp hJ)
    rwa [centralizer_killSubgroup_vanishingIdeal] at h
  have h := hId hred (vanishingIdeal k A C) ((isGCompletelyReducible_map_iff_closure C).mp hC)
  have heq : closureIdentityIdeal (killSubgroup (k := k) (vanishingIdeal k A C)) =
      centralizerIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k))) := by
    rw [centralizerIdentityIdeal_eq_closureIdentityIdeal]
    have hv : vanishingIdeal k A (killSubgroup (k := k) (vanishingIdeal k A C)) =
        vanishingIdeal k A C := vanishingIdeal_killSubgroup _
    apply le_antisymm
    · exact closureIdentityIdeal_le _ _ (hv.le.trans (vanishingIdeal_le_closureIdentityIdeal C))
        (killsIdeal_one (k := k) _)
    · exact closureIdentityIdeal_le _ _ (hv.ge.trans (vanishingIdeal_le_closureIdentityIdeal _))
        (killsIdeal_one (k := k) _)
  have key : ∀ (I I' : Ideal A) [I.IsHopfIdeal k] [I'.IsHopfIdeal k], I = I' →
      IsReductive k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) →
        IsReductive k ((Spec ↧(A ⧸ I')).asOver (Spec ↧k)) := by
    intro I I' _ _ e hI
    subst e
    exact hI
  exact key _ _ heq h

/-- **`C_G(H)°` is reductive for `G`-completely reducible closed `H`** (the closed-subgroup form,
formerly the cited hypothesis `CentralizerIdentityReductiveOfGCR`, now derived from
`CentralizerGCROfGCR` and `IdentityComponentReductiveOfGCR`). Let `G = Spec A` be
reductive and `H = killSubgroup K` a closed subgroup. If `H` is `G`-completely reducible then
`C_G(H)°` is reductive. -/
theorem isReductive_centralizerIdentity_of_cited
    (hCent : CentralizerGCROfGCR k A) (hId : IdentityComponentReductiveOfGCR k A) :
    IsReductive k ((Spec ↧A).asOver (Spec ↧k)) →
      ∀ (K : Ideal A) [K.IsHopfIdeal k],
        IsGCompletelyReducible k A
          ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) →
        IsReductive k ((Spec ↧(A ⧸ centralizerIdentityIdeal k A
          ((killSubgroup (k := k) K : Subgroup (WithConv (A →ₐ[k] k))) :
            Set (WithConv (A →ₐ[k] k))))).asOver (Spec ↧k)) :=
  fun hred _ _ hK => isReductive_centralizerIdentity_of_isGCompletelyReducible hCent hId hred _ hK

end GroupScheme
end AlgebraicGeometry
