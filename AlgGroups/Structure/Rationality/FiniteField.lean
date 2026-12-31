import AlgGroups.Structure.Disconnected.FiniteAction.Abelian
import AlgGroups.Structure.Rationality.GaloisAction

/-! # Finite supplements over finite fields -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme

variable {F k A : Type u} [Field F] [Field k] [Algebra F k] [Finite F]
  [CommRing A] [HopfAlgebra F A] [Algebra.IsAlgebraic F k] [Algebra.FiniteType F A]
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Pt" => WithConv ((k ⊗[F] A) →ₐ[k] k)

private theorem local_finite (H : Subgroup Pt) [Group.FG H] : Finite H := by
  obtain ⟨X,hX,hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := F) (A := A)
  let Z := (fun p : H × A => p.1.val.ofConv (1 ⊗ₜ[F] p.2)) '' (X ×ˢ (S : Set A))
  have : Finite Z := (hf.prod S.finite_toSet).image _
  let E := IntermediateField.adjoin F Z
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    fun _ _ => Algebra.IsIntegral.isIntegral _
  have : Finite E := Module.finite_of_finite F
  let j := (extPts F k A k).symm.toMonoidHom.comp (convPost F A E.val)
  have he : (j.range : Set Pt).Finite := by
    apply finite_with_values hS (V := fun _ => E) (fun _ => Set.toFinite _)
    rintro _ ⟨x,rfl⟩ a _
    rw [← extPts_apply]
    change ((extPts F k A k) ((extPts F k A k).symm _)).ofConv _ ∈ E
    rw [MulEquiv.apply_symm_apply,convPost_ofConv_apply]
    exact Subtype.property _
  have hi : (⊤ : Subgroup H) ≤ j.range.comap H.subtype := by
    rw [← hX]
    refine (Subgroup.closure_le _).mpr ?_
    intro x hx
    let f := (extPts F k A k x.val).ofConv
    have hv : Algebra.adjoin F (S : Set A) ≤ E.toSubalgebra.comap f := by
      apply Algebra.adjoin_le
      intro a ha
      change f a ∈ E
      rw [show f a = x.val.ofConv (1 ⊗ₜ[F] a) from extPts_apply _ _ _]
      exact IntermediateField.subset_adjoin F Z ⟨(x,a),⟨hx,ha⟩,rfl⟩
    rw [hS] at hv
    let g := f.codRestrict E.toSubalgebra (fun a => hv (show a ∈ ⊤ from trivial))
    refine ⟨toConv g,(extPts F k A k).injective ?_⟩
    change extPts F k A k ((extPts F k A k).symm _) = _
    rw [MulEquiv.apply_symm_apply]
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    rw [convPost_ofConv_apply]
    rfl
  exact Set.Finite.subset he (show (H : Set Pt) ⊆ j.range from
    fun x hx => hi (show (⟨x,hx⟩ : H) ∈ ⊤ from trivial))

theorem finite_base_reps (H : Subgroup Pt) [H.FiniteIndex] :
    (twistAction F k A).HasStableReps H := by
  obtain ⟨S,hS,hs,_,h⟩ := FiniteOrbitAction.finite_generators (H := H) (L := ⊤)
    (ρ := twistAction F k A) (fun _ _ _ => trivial) (fun g => ⟨g,trivial,by simp⟩)
  exact ⟨S,local_finite S,hs,h⟩

end AlgebraicGeometry.GroupScheme
