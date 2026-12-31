import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.PGroup
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.OrdinaryIndices

/-! # The direct product in Remark 5.9

Use the decomposition on geometric points. The connected factor is
G° and its complement S centralises it. The index on the image side
is one, even though the ordinary quotient is isomorphic to S. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "K" => identityComponentIdeal k A
local notation "T" => killSubgroup (k := k) K
local notation "L" => pointDerivationKill (k := k) K

variable (S : Subgroup (WithConv (A →ₐ[k] k)))
    (hd : S.IsComplement' (killSubgroup (k := k) (identityComponentIdeal k A)))
    (hs : S ≤ centralizer (killSubgroup (k := k) (identityComponentIdeal k A) :
      Set (WithConv (A →ₐ[k] k))))

include hd hs

private theorem centralizer_complement :
    T ⊓ centralizer ((⊤ : Subgroup Pt) : Set Pt) = T ⊓ centralizer (T : Set Pt) := by
  refine le_antisymm (inf_le_inf_left _ (centralizer_le (show (T : Set Pt) ⊆
    (⊤ : Subgroup Pt) from fun _ _ => mem_top _))) ?_
  rintro x ⟨hx,hc⟩
  refine ⟨hx,mem_centralizer_iff.mpr fun y _ => ?_⟩
  obtain ⟨s,h₁,t,h₂,rfl⟩ := mem_sup_of_normal_right.mp
    (hd.sup_eq_top.ge (mem_top y))
  rw [mul_assoc,mem_centralizer_iff.mp hc t h₂,← mul_assoc,
    ← mem_centralizer_iff.mp (hs h₁) x hx,mul_assoc]

private theorem lieFixed_complement :
    L ⊓ lieFixed (⊤ : Subgroup Pt) = L ⊓ lieFixed T := by
  refine le_antisymm (fun D h => ⟨h.1,fun t _ => h.2 t (mem_top _)⟩) ?_
  intro D h
  refine ⟨h.1,fun y _ => ?_⟩
  obtain ⟨s,h₁,t,h₂,rfl⟩ := mem_sup_of_normal_right.mp
    (hd.sup_eq_top.ge (mem_top y))
  rw [Ad_mul_apply',h.2 t h₂]
  refine Ad_eq_self_of_forall_commute (Γ := T) (fun x hx =>
    (mem_centralizer_iff.mp (hs h₁) x hx).symm) ?_
  rw [vanishingIdeal_killSubgroup]
  exact h.1

/-- **Journal Remark 5.9**, the product G = H = K × S. -/
theorem remark_5_9_product :
    (IsSeparableFor (k := k) K (⊤ : Subgroup Pt) ↔ IsSeparableFor (k := k) K T) ∧
    imageIndex ⊤ T (centraliserPoints k K) = 1 ∧
    Nonempty ((Pt ⧸ T) ≃* S) ∧ (T).relIndex ⊤ = Nat.card S := by
  refine ⟨?_,?_,⟨hd.QuotientMulEquiv⟩,by rw [relIndex_top_right,hd.index_eq_card]⟩
  · rw [IsSeparableFor,IsSeparableFor,relative_centraliser_eq,relative_centraliser_eq,
      centralizer_complement S hd hs,lieFixed_complement S hd hs]
  · have he : T ⊔ centralizer (T : Set Pt) = ⊤ :=
      top_unique (hd.symm.sup_eq_top.ge.trans (sup_le_sup_left hs _))
    rw [imageIndex,top_inf_eq,top_inf_eq,centraliser_points_eq,he,relIndex_self]

/-- The last divisibility assertion of Remark 5.9, with the necessary
nontriviality of the finite p-group specified. -/
theorem remark_5_9_product_dvd {p : ℕ} [Fact p.Prime] [CharP k p] [Finite S] [Nontrivial S]
    (hp : IsPGroup p S) :
    imageIndex ⊤ T (centraliserPoints k K) = 1 ∧ p ∣ (T).relIndex ⊤ := by
  obtain ⟨_,hi,_,he⟩ := remark_5_9_product S hd hs
  obtain ⟨n,hn,hcard⟩ := hp.nontrivial_iff_card.mp inferInstance
  exact ⟨hi,by rw [he,hcard]; exact dvd_pow_self p hn.ne'⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
