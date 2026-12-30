import Papers.OnRelativeCompleteReducibility.Rationality.Levis.Immersion
import Papers.OnRelativeCompleteReducibility.Schemes.Morphisms.AffineChange

/-! # Base change of an affine subgroup in a different presentation -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A : Type u} [CommRing A] [HopfAlgebra F A]
  {D : Type u} [CommRing D] [HopfAlgebra k D]
  {I : Ideal A} {J : Ideal D} {e : D ≃ₐc[k] k ⊗[F] A}

/-- Compatibility of the ideals over F and k under an identification
of the ambient coordinate algebras. -/
def ExtendsIdeal (e : D ≃ₐc[k] k ⊗[F] A) (I : Ideal A) (J : Ideal D) : Prop :=
  extendIdeal F k I = J.map e.toAlgEquiv.toAlgHom.toRingHom

lemma killsIdeal_pointExt (I : Ideal A) (z : WithConv (A →ₐ[F] F)) :
    KillsIdeal k _ (extendIdeal F k I) (pointExt k z) ↔ KillsIdeal F A I z := by
  rw [extendIdeal,killsIdeal_map_includeRight_iff,extPts_pointExt]
  constructor
  · intro h a ha
    have he := h a ha
    rw [convPost_ofConv_apply] at he
    exact (algebraMap F k).injective (he.trans (map_zero _).symm)
  · intro h a ha
    rw [convPost_ofConv_apply,h a ha,map_zero]

theorem ExtendsIdeal.point (h : ExtendsIdeal e I J) (z : WithConv (A →ₐ[F] F)) :
    KillsIdeal k _ J (kPointsPullHom e.toBialgHom (pointExt k z)) ↔ KillsIdeal F A I z := by
  rw [← killsIdeal_pointExt (k := k) I z,show extendIdeal F k I =
    J.map e.toBialgHom.toAlgHom.toRingHom from h,killsIdeal_map_bialgHom_iff]
  rfl

lemma cocharFactorsThrough_map_bialgHom_iff {B : Type u} [CommRing B] [HopfAlgebra k B]
    (f : D →ₐc[k] B) (J : Ideal D) (c : Cocharacter k (Spec[k] B)) :
    CocharFactorsThrough (J.map f.toAlgHom.toRingHom) c ↔
      CocharFactorsThrough J (cocharPush f c) := by
  change J.map f.toAlgHom.toRingHom ≤ RingHom.ker (cocharAlg k c).toRingHom ↔ _
  rw [Ideal.map_le_iff_le_comap]
  constructor
  · intro hp a ha
    rw [cocharAlg_cocharPush]
    exact hp ha
  · intro hp a ha
    have he := hp a ha
    rw [cocharAlg_cocharPush] at he
    exact he

theorem ExtendsIdeal.cocharacter (h : ExtendsIdeal e I J)
    (c : Cocharacter F (Spec[F] A)) :
    CocharFactorsThrough J (cocharPush e.toBialgHom (cocharExt k c)) ↔
      CocharFactorsThrough I c := by
  rw [← cocharFactorsThrough_map_bialgHom_iff,
    ← show extendIdeal F k I = J.map e.toBialgHom.toAlgHom.toRingHom from h,
    cocharFactorsThrough_extendIdeal_iff]

lemma ExtendsIdeal.mem (h : ExtendsIdeal e I J) (a : D) :
    e a ∈ extendIdeal F k I ↔ a ∈ J := by
  rw [show extendIdeal F k I = J.map e.toAlgEquiv.toAlgHom.toRingHom from h,
    Ideal.mem_map_iff_of_surjective _ e.toAlgEquiv.surjective]
  exact ⟨fun ⟨x,hx,he⟩ => e.injective he ▸ hx,fun ha => ⟨a,ha,rfl⟩⟩

variable [I.IsHopfIdeal F] [J.IsHopfIdeal k]

/-- Coordinate algebras of the subgroup, with their bialgebra structure. -/
noncomputable def ExtendsIdeal.equiv (h : ExtendsIdeal e I J) : (D ⧸ J) ≃ₐc[k] k ⊗[F] (A ⧸ I) :=
  quotBialgEquivOfSurjective J ((scalarQuotient F k I).comp e.toBialgHom)
    ((scalarQuotient_surjective F k I).comp e.toAlgEquiv.surjective) fun a => by
      rw [← h.mem,← scalarQuotient_ker]
      rfl

end AlgebraicGeometry.GroupScheme
