import AlgGroups.Structure.Disconnected.FiniteSupplements.Affine
import AlgGroups.Structure.Morphisms.Quotient.Existence
import AlgGroups.Structure.Radical.Commuting

/-! # The quotient of the reduced normaliser by the reduced centraliser -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (Bialgebra.Quotient.mkBialgHom (R := k) I)

/-- The scheme kernel of this quotient is the reduced centraliser. -/
theorem smooth_normaliser_quotient (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] :
    let R := vanishingIdeal k A (normaliserPoints k I)
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (π : B →ₐc[k] (A ⧸ R)), Function.Surjective (pull π) ∧
      (pull π).ker = (centraliserPoints k I).comap (inc R) ∧
      kerIdeal π = vanishingIdeal k (A ⧸ R) (pull π).ker := by
  intro R
  let H := (centraliserPoints k I).comap (inc R)
  have hn (x : Pt (A ⧸ R)) : inc R x ∈ normaliserPoints k I :=
    (reduced_normaliser I).2.le ((inc_range R).le ⟨x,rfl⟩)
  have hc : ((centraliserPoints k I).subgroupOf (normaliserPoints k I)).Normal := inferInstance
  have : H.Normal := by
    constructor
    intro x hx g
    rw [mem_comap,map_mul,map_mul,map_inv]
    exact hc.conj_mem ⟨_,hn x⟩ hx ⟨_,hn g⟩
  have hH : IsZariskiClosedPoints H := by
    let J := (centraliserIdeal k A I).map (Ideal.Quotient.mk R)
    have : J.IsHopfIdeal k := isHopfIdeal_map_mk R _
    have he : H = V J := by
      ext x
      rw [mem_comap,mem_killSubgroup_iff]
      exact (mem_killSubgroup_iff _ _).trans (killsIdeal_map_mk_iff R _ x).symm
    rw [he]
    exact isZariskiClosedPoints_killSubgroup J
  obtain ⟨B,_,_,_,_,π,hs,hk,hr⟩ := SmoothQuotient.exists_quotient H hH
  exact ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,π,hs,hk,by rw [hk,hr]⟩

/-- Existence of the quotient with all three hypotheses used in §6
and for the Lie action in §4. Here the actor is K°, inside the ambient G. -/
theorem exists_lie_quotient (K : Ideal A) [K.IsHopfIdeal k]
    (hK : IsReductive k (Spec[k] (A ⧸ K))) :
    let I := Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
    let R := vanishingIdeal k A (normaliserPoints k I)
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (π : B →ₐc[k] (A ⧸ R)), Function.Surjective (pull π) ∧
      (pull π).ker = (centraliserPoints k I).comap (inc R) ∧
      kerIdeal π = vanishingIdeal k (A ⧸ R) (pull π).ker := by
  intro I
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))
  have : IsDomain (A ⧸ I) := isDomain_of_bialgEquiv e
  exact smooth_normaliser_quotient I

end AlgebraicGeometry.GroupScheme
