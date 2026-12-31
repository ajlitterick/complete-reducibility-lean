import AlgGroups.Structure.Isogeny.TorusKernel
import CompleteReducibility.Relative.Morphisms.RationalComparison
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Rationality.CocharacterLift

/-! # GLR Lemma 7.3

The forward implication tests lifts in M. For the reverse implication
an arbitrary cocharacter of G need not centralise all components of C.
We compare its contracting subgroup with that of a lift through M.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {F k B D E : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
  [Algebra.IsAlgebraic F k]
  [CommRing B] [HopfAlgebra F B] [Algebra.FiniteType F B]
  [CommRing D] [HopfAlgebra F D] [Algebra.FiniteType F D]
  [CommRing E] [HopfAlgebra F E] [Algebra.FiniteType F E]
  {m : (k ⊗[F] D) →ₐc[k] (k ⊗[F] E)} {π : (k ⊗[F] B) →ₐc[k] (k ⊗[F] D)}
  [_root_.IsReduced ((k ⊗[F] D) ⧸ kerIdeal π)]
local notation:max "Geo" Y:max => (k ⊗[F] Y)
local notation:max "Pt" Y:max => WithConv (Y →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" g:max => kPointsPullHom (k := k) g

private theorem reflect_torus_kernel (hG : IsReductive k (Spec[k] (Geo D)))
    (hQ : IsReductive k (Spec[k] (Geo B))) (hπ : DefinedMap F π)
    (hT : IsTorus k (Spec[k] (Geo D ⧸ closureIdentityIdeal (pull π).ker)))
    (hs : StableSupplement F m π) (H : Subgroup (Pt (Geo D)))
    (h : IsGCompletelyReducibleOver F ((H.map (pull π)).map
      (Spec.mapMulEquiv (R := k) (S := Geo B) (T := k)).toMonoidHom)) :
    RationalConjugacyTest F ⊤ H := by
  have := isReduced_of_isReductive hG
  have := isReduced_of_isReductive hQ
  have hsur : Function.Surjective (pull π) := by
    intro y
    obtain ⟨x,hx⟩ := hs.onto y
    rw [kPointsPullHom_comp] at hx
    exact ⟨_,hx⟩
  intro c hr _ hp
  have hp' : H.map (pull π) ≤ parSubgroup k k (cocharPush π c) := by
    rintro _ ⟨x,hx,rfl⟩
    exact kPointsPullHom_mem_parSubgroup_cocharPush π c (hp hx)
  obtain ⟨v,hv,_,hrv,hvx⟩ := (rational_absolute_test hQ _).mp h
    (cocharPush π c) (hπ.cochar hr) (fun _ => trivial) hp'
  obtain ⟨u,hu,rfl⟩ := lift_uni π hsur c hv
  obtain ⟨a,ha,n,hn,he⟩ := hs.rational_lift hπ (hπ.cochar hr)
  have hu' := transfer_uni_torus_kernel π hT hn he hu
  refine ⟨u,hu,trivial,hπ.descend_uni (hs.kernel_levi a) ha hu' hrv,fun x hx => ?_⟩
  have hup := (mem_parSubgroup_iff k k c u).mpr ((mem_uniSubgroup_iff k k c u).mp hu).1
  refine reflect_levi_in_parabolic π c
    (fun w hw hkw => eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup _
      (hs.kernel_levi a hkw) (transfer_uni_torus_kernel π hT hn he hw))
    (mul_mem (mul_mem (inv_mem hup) (hp hx)) hup) ?_
  rw [map_mul,map_mul,map_inv]
  exact hvx _ ⟨x,hx,rfl⟩

/-- Journal Lemma 7.3 with the supplement of Lemma 7.1.
The kernel C is normal by construction. The isogeny M → G/C
has reductive source and target. The condition that C centralises M°
is explicit here, as follows from M° = [K°, K°] and C = C_G(K°). -/
theorem lemma_7_3 (hG : IsReductive k (Spec[k] (Geo D)))
    (hQ : IsReductive k (Spec[k] (Geo B))) (hπ : DefinedMap F π)
    (hT : IsTorus k (Spec[k] (Geo D ⧸ closureIdentityIdeal (pull π).ker)))
    (hM : IsReductive k (Spec[k] (Geo E))) (hm : GroundImmersion F m)
    (hs : Function.Surjective (pull (m.comp π))) (hf : Finite (pull (m.comp π)).ker)
    (hk : ∀ x ∈ (pull π).ker, ∀ y ∈ (V (identityComponentIdeal k (Geo E))).map (pull m),
      Commute x y)
    (H : Subgroup (Points (Spec[k] (Geo D)) (baseSpec k))) :
    IsGCompletelyReducibleOver F H ↔
      IsGCompletelyReducibleOver F (H.map (affinePoints (A := Geo B) (D := Geo D) π)) := by
  have hu := StableSupplement.of_ground hM hm.defined hs hf hk
  let e := (Spec.mapMulEquiv (R := k) (S := Geo D) (T := k)).toMonoidHom
  have hc : RationalConjugacyTest F ⊤ (H.comap e) ↔
      IsGCompletelyReducibleOver F (((H.comap e).map (pull π)).map
        (Spec.mapMulEquiv (R := k) (S := Geo B) (T := k)).toMonoidHom) :=
    ⟨hu.forward hQ hπ le_top,reflect_torus_kernel hG hQ hπ hT hu _⟩
  have he := (rational_absolute_test (F := F) hG (H.comap e)).trans hc
  rw [transport_image,map_comap_eq_self_of_surjective (show Function.Surjective e from
    Spec.mapMulEquiv.surjective)] at he
  exact he

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
