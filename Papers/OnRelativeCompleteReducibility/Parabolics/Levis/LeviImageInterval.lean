import AlgGroups.Structure.Levi.ImageInterval
import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviImage
import CompleteReducibility.UnipotentConjugacy

/-! # The interval of subgroups between U(c) and P(c) -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

section Field

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

variable [IsAlgClosed k] {c : Cocharacter k (Spec[k] A)}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Minimality is unchanged on passing to the image, for *any*
subfamily of parabolics. Only the unipotent order is used. -/
theorem minimal_overgroup_iff_leviImage (hG : IsReductive k (Spec[k] A))
    {p : Subgroup (Points (Spec[k] A) (baseSpec k)) → Prop}
    (hp : ∀ P, p P → IsRParabolic k A P) (hh : H ≤ dynamicParabolic k A c) :
    Minimal (fun Q => p Q ∧ H ≤ Q) (dynamicParabolic k A c) ↔
    Minimal (fun Q => p Q ∧ leviImage c H ≤ Q) (dynamicParabolic k A c) := by
  have he {Q} (hq : p Q) (hl : Q ≤ dynamicParabolic k A c) :
      leviImage c H ≤ Q ↔ H ≤ Q := by
    obtain ⟨d, rfl⟩ := hp Q hq
    exact leviImage_le_iff_of_unipotent_le hh (BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hl)
  constructor
  · intro h
    exact ⟨⟨h.prop.1, (leviImage_le c H).trans (dynamicLevi_le_dynamicParabolic _ _ _)⟩,
      fun _ hq hl => h.2 ⟨hq.1, (he hq.1 hl).mp hq.2⟩ hl⟩
  · intro h
    exact ⟨⟨h.prop.1, hh⟩, fun _ hq hl => h.2 ⟨hq.1, (he hq.1 hl).mpr hq.2⟩ hl⟩

end Field

end AlgebraicGeometry.GroupScheme
