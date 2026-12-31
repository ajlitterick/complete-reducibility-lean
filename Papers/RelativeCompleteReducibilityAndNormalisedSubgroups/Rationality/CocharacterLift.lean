import AlgGroups.Structure.Morphisms.Quotient.RationalLift
import AlgGroups.Structure.Rationality.ClosedImmersion
import AlgGroups.Structure.Rationality.DerivedStability

/-! # GLR Lemma 7.2

The indicated isogeny has target N/C. This is the application of
the lemma in the paper, with G replaced by N throughout the lemma.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {F k B D E : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
  [CommRing B] [HopfAlgebra F B] [Algebra.FiniteType F B]
  [CommRing D] [HopfAlgebra F D] [Algebra.FiniteType F D]
  [CommRing E] [HopfAlgebra F E] [Algebra.FiniteType F E]
  {m : (k ⊗[F] D) →ₐc[k] (k ⊗[F] E)} {π : (k ⊗[F] B) →ₐc[k] (k ⊗[F] D)}
local notation:max "Geo" Y:max => (k ⊗[F] Y)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" g:max => kPointsPullHom (k := k) g

omit [Algebra.FiniteType F B] [Algebra.FiniteType F D] in
theorem StableSupplement.of_ground (hM : IsReductive k (Spec[k] (Geo E)))
    (hm : DefinedMap F m) (hs : Function.Surjective (pull (m.comp π)))
    (hf : Finite (pull (m.comp π)).ker)
    (hk : ∀ x ∈ (pull π).ker, ∀ y ∈ (V (identityComponentIdeal k (Geo E))).map (pull m),
      Commute x y) : StableSupplement F m π := by
  refine ⟨hM,hs,hf,?_,hk⟩
  rintro γ _ ⟨x,hx,rfl⟩
  exact ⟨_,twist_identity γ x hx,hm.transport γ.toAlgHom x⟩

variable [Algebra.IsAlgebraic F k] [_root_.IsReduced (k ⊗[F] B)]
  [_root_.IsReduced ((k ⊗[F] D) ⧸ kerIdeal π)]

/-- Journal Lemma 7.2 for N/C. The supplied supplement M has
finite kernel under restriction of π, and M° lies in K° so is
centralised by the kernel C of π. -/
theorem lemma_7_2 (hM : IsReductive k (Spec[k] (Geo E))) (hm : GroundImmersion F m)
    (hπ : DefinedMap F π) (hs : Function.Surjective (pull (m.comp π)))
    (hf : Finite (pull (m.comp π)).ker)
    (hk : ∀ x ∈ (pull π).ker, ∀ y ∈ (V (identityComponentIdeal k (Geo E))).map (pull m),
      Commute x y)
    {d : Cocharacter k (Spec[k] (Geo B))} (hd : RationalCochar F d) :
    ∃ c : Cocharacter k (Spec[k] (Geo B)), RationalCochar F c ∧
      dynamicParabolic k (Geo B) c = dynamicParabolic k (Geo B) d ∧
      dynamicLevi k (Geo B) c = dynamicLevi k (Geo B) d ∧
      ∃ a : Cocharacter k (Spec[k] (Geo E)), RationalCochar F a ∧
        c = cocharPush π (cocharPush m a) := by
  have h := StableSupplement.of_ground hM hm.defined hs hf hk
  obtain ⟨a,ha,n,hn,he⟩ := h.rational_lift hπ hd
  refine ⟨_,hπ.cochar ha,?_,?_,a,hm.cochar ha,rfl⟩
  · ext x
    obtain ⟨y,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Geo B) (T := k)).surjective x
    rw [mem_dynamicParabolic_mapMulEquiv_iff,mem_dynamicParabolic_mapMulEquiv_iff,
      he.mem_parSubgroup_iff hn]
  · ext x
    obtain ⟨y,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Geo B) (T := k)).surjective x
    rw [mem_dynamicLevi_mapMulEquiv_iff,mem_dynamicLevi_mapMulEquiv_iff,he.leviSubgroup_eq hn]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
