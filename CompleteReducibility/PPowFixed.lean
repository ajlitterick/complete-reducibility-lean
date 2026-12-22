import AlgGroups.Structure.Lie.SubtorusWeights
import CompleteReducibility.ReductiveCentralizer

/-!
# The `p`-map on weight vectors fixed by a `G`-completely reducible subgroup

`pPow_eq_zero_disc`: for `p` odd, `J ≤ G(k)` `G`-completely reducible and `S` a maximal torus of `C_G(J)°`, a
vector `v ∈ Lie(G)^J` of `S`-weight `χ ≠ 0` has `v^[p] = 0`, provided the `J`-fixed vectors of weight `p χ` lie in
`Lie(C_G(J)_red)`. Otherwise `p χ` would be a root of the reductive group `C_G(J)°`, and pairing with its coroot
gives `2 ∈ pℤ`. `G` need not be connected.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

open PointDerivation
open scoped MonObj

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- **The `p`-map kills `J`-fixed weight vectors.** Let `G = Spec A` be reductive, possibly disconnected, over a
field of odd characteristic `p`, `J` a `G`-completely reducible subgroup, `S` a maximal torus of `C_G(J)°` and
`χ ≠ 0` a character of `S`. If the `J`-fixed vectors of weight `p χ` lie in `Lie(C_G(J)_red)`, then `v^[p] = 0`
for every `J`-fixed vector `v` of weight `χ`. -/
theorem pPow_eq_zero_disc [_root_.IsReduced A] (p : ℕ) [Fact p.Prime] [CharP k p] (hodd : p ≠ 2)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hCent : CentralizerGCROfGCR k A) (hId : IdentityComponentReductiveOfGCR k A)
    (J : Subgroup (WithConv (A →ₐ[k] k)))
    (hJ : IsGCompletelyReducible k A (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    {I : Ideal (A ⧸ centralizerIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k))))}
    (hI : IsMaxTorusIdeal k (A ⧸ centralizerIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k)))) I)
    {I_S : Ideal A} [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)] (hSI : I.comap (Ideal.Quotient.mk _) = I_S)
    (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k))) {χ : CharLattice k I_S} (hχ : χ ≠ 0)
    {v : PointDerivation k A} (hv : v ∈ lieFixed J ⊓ pdWeightSpace I_S hS χ)
    (hpχ : lieFixed J ⊓ pdWeightSpace I_S hS (p • χ) ≤ lieCentralizerRed J) : pPow p v = 0 := by
  have := hI.isHopfIdeal
  have := hI.isDomain
  have hwJ : pPow p v ∈ lieFixed J := fun g hg => by rw [Ad_pPow, hv.1 g hg]
  have hwS : pPow p v ∈ pdWeightSpace I_S hS (p • χ) := pPow_mem_pdWeightSpace_smul p I_S hS hv.2
  have hC := hpχ ⟨hwJ, hwS⟩
  rw [lieCentralizerRed_eq_lieCentralizerIdentity] at hC
  exact eq_zero_of_mem_pdWeightSpace_nsmul_of_isReductive p Fact.out hodd _
    (isReductive_centralizerIdentity_of_isGCompletelyReducible hCent hId hred J hJ) hI hS hSI hχ ⟨hC, hwS⟩

end GroupScheme
end AlgebraicGeometry
