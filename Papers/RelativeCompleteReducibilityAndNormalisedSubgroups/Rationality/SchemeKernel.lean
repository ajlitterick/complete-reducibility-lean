import AlgGroups.Structure.Morphisms.FiniteKernel
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Rationality.StableSupplement

/-! # Finiteness of the scheme kernel of the restricted quotient map -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct Pointwise
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A B D M : Type u} [Field k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [CommRing D] [HopfAlgebra k D]
  [CommRing M] [HopfAlgebra k M] [Algebra.FiniteType k M]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable {K J : Ideal A} [K.IsHopfIdeal k] [J.IsHopfIdeal k]
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation "N" => normaliserPoints k I₀
local notation "C" => centraliserPoints k I₀

theorem GeometricSupplement.restriction (h : GeometricSupplement (k := k) K J)
    {j : A →ₐc[k] D} {π : B →ₐc[k] D} {m : D →ₐc[k] M}
    (hj : Function.Surjective j) (hn : (pull j).range = N)
    (hs : Function.Surjective (pull π)) (hk : (pull π).ker = (C).comap (pull j))
    (hm : Function.Surjective m) (he : (pull (m.comp j)).range = V J) :
    Function.Surjective (pull (m.comp π)) ∧ Finite (pull (m.comp π)).ker ∧
      Module.Finite k (M ⧸ kerIdeal (m.comp π)) := by
  have hf : Finite (pull (m.comp π)).ker := by
    have := h.intersection
    let i : (pull (m.comp π)).ker → ↥(V J ⊓ C : Subgroup (Pt A)) := fun x =>
      ⟨pull (m.comp j) x.val,he.le ⟨_,rfl⟩,by
        rw [kPointsPullHom_comp,MonoidHom.comp_apply]
        change pull m x.val ∈ (C).comap (pull j)
        rw [← hk,MonoidHom.mem_ker]
        have hx := MonoidHom.mem_ker.mp x.property
        exact hx⟩
    have hi : Function.Surjective (m.comp j) := hm.comp hj
    exact Finite.of_injective i fun x y heq =>
      Subtype.ext (injective_kPointsPullHom_of_surjective hi (congrArg Subtype.val heq))
  refine ⟨?_,hf,finite_kernel _ hf⟩
  intro y
  obtain ⟨n,rfl⟩ := hs y
  have hN : pull j n ∈ (N : Set (Pt A)) := hn.le ⟨n,rfl⟩
  rw [h.product] at hN
  obtain ⟨x,hx,c,hc,eq⟩ := hN
  obtain ⟨z,rfl⟩ := he.ge hx
  have hz : (pull m z)⁻¹ * n ∈ (pull π).ker := by
    rw [hk,mem_comap,map_mul,map_inv,← MonoidHom.comp_apply,← kPointsPullHom_comp,
      ← eq,inv_mul_cancel_left]
    exact hc
  rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at hz
  rw [kPointsPullHom_comp]
  exact ⟨z,hz⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
