import AlgGroups.Structure.Morphisms.Quotient.RationalLift
import AlgGroups.Structure.Rationality.ClosedImmersion
import CompleteReducibility.LinearlyReductiveSubgroupCR
import CompleteReducibility.Relative.Descent.Conjugacy

/-! # Comparing the two rational conjugacy tests

The forward implication uses a lift of a multiple. In the reverse
implication we lift the unipotent conjugator itself and descend it
by uniqueness on the tensor square.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

section Restriction

variable {F k A D : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [CommRing D] [HopfAlgebra F D]
local notation:max "Geo" R:max => (k ⊗[F] R)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable [IsAlgClosed k] {j : (k ⊗[F] A) →ₐc[k] (k ⊗[F] D)}

theorem GroundImmersion.restrict_test (hj : GroundImmersion F j)
    (X : Subgroup (Pt (Geo A))) (hx : X ≤ (pull j).range) (H : Subgroup (Pt (Geo D))) :
    RationalConjugacyTest (k := k) (A := A) F X (H.map (pull j)) ↔
      RationalConjugacyTest (k := k) (A := D) F (X.comap (pull j)) H := by
  constructor
  · intro h c hr hc hp
    obtain ⟨v,hv,hi,hrv,hl⟩ := h (cocharPush j c) (hj.defined.cochar hr)
      (fun t => by rw [push_eval]; exact hc t) (by
        rintro _ ⟨x,hx',rfl⟩
        exact kPointsPullHom_mem_parSubgroup_cocharPush _ c (hp hx'))
    obtain ⟨u,rfl⟩ := hx hi
    refine ⟨u,(kPointsPullHom_mem_uniSubgroup_cocharPush_iff hj.surj c u).mp hv,hi,
      hj.point hrv,fun x hx' => ?_⟩
    rw [← kPointsPullHom_mem_leviSubgroup_cocharPush_iff j hj.surj, map_mul,map_mul,map_inv]
    exact hl _ ⟨x,hx',rfl⟩
  · intro h c hr hc hp
    obtain ⟨d,rfl⟩ := hj.lift_cochar fun t => hx (hc t)
    obtain ⟨u,hu,hi,hru,hl⟩ := h d (hj.cochar hr)
      (fun t => by rw [mem_comap,← push_eval]; exact hc t)
      (fun x hx' => (kPointsPullHom_mem_parSubgroup_cocharPush_iff j hj.surj d x).mp
        (hp ⟨x,hx',rfl⟩))
    refine ⟨pull j u,kPointsPullHom_mem_uniSubgroup_cocharPush _ _ hu,hi,hj.defined.point hru,?_⟩
    rintro _ ⟨x,hx',rfl⟩
    rw [← map_inv,← map_mul,← map_mul]
    exact kPointsPullHom_mem_leviSubgroup_cocharPush _ d (hl x hx')

end Restriction


variable {F k B D R : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
  [CommRing B] [HopfAlgebra F B] [Algebra.FiniteType F B]
  [CommRing D] [HopfAlgebra F D] [Algebra.FiniteType F D]
  [CommRing R] [HopfAlgebra k R] [Algebra.FiniteType k R]
  {m : (k ⊗[F] D) →ₐc[k] R} {π : (k ⊗[F] B) →ₐc[k] (k ⊗[F] D)}
  [_root_.IsReduced ((k ⊗[F] D) ⧸ kerIdeal π)]
local notation:max "Geo" Y:max => (k ⊗[F] Y)
local notation:max "Pt" Y:max => WithConv (Y →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" g:max => kPointsPullHom (k := k) g

theorem StableSupplement.forward [Algebra.IsAlgebraic F k] (hs : StableSupplement F m π)
    (hQ : IsReductive k (Spec[k] (Geo B))) (hπ : DefinedMap F π)
    {X H : Subgroup (Pt (Geo D))} (hX : (V (identityComponentIdeal k R)).map (pull m) ≤ X)
    (h : RationalConjugacyTest F X H) :
    IsGCompletelyReducibleOver F ((H.map (pull π)).map
      (Spec.mapMulEquiv (R := k) (S := Geo B) (T := k)).toMonoidHom) := by
  have := isReduced_of_isReductive hQ
  apply (rational_top_iff _).mp
  apply RelativeCocharacterCriterionOver.descend hQ (defined_top hQ)
  rintro _ ⟨d,hd,rfl⟩ hp
  obtain ⟨a,hr,n,hn,ha⟩ := hs.rational_lift hπ hd.1
  let c := cocharPush m a
  have hc (t : kˣ) : cocharEval c t ∈ X := hX (component_mem (m := m) a t)
  have hP : H ≤ parSubgroup k k c := by
    intro x hx
    apply hs.par_preimage
    rw [ha.mem_parSubgroup_iff hn]
    exact (mem_dynamicParabolic_mapMulEquiv_iff k (Geo B) d _).mp
      (hp ⟨_,⟨x,hx,rfl⟩,rfl⟩)
  obtain ⟨u,hu,_,hr',hl⟩ := h c hr hc hP
  have hv := kPointsPullHom_mem_parSubgroup_cocharPush π c
    ((mem_parSubgroup_iff k k c u).mpr ((mem_uniSubgroup_iff k k c u).mp hu).1)
  rw [ha.mem_parSubgroup_iff hn] at hv
  apply hd.witness_of_conj (hπ.point hr') (by rw [ClosedSubgroupScheme.top_pointsSubgroup]; trivial)
    ((mem_dynamicParabolic_mapMulEquiv_iff k (Geo B) d _).mpr hv)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hy := kPointsPullHom_mem_leviSubgroup_cocharPush π c (hl x hx)
  rw [ha.leviSubgroup_eq hn,map_mul,map_mul,map_inv] at hy
  have hy' := (mem_dynamicLevi_mapMulEquiv_iff k (Geo B) d _).mpr hy
  rw [map_mul,map_mul,map_inv] at hy'
  exact hy'

section Reflection

variable {k A B : Type u} [Field k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- In a given parabolic it suffices to rule out a nontrivial
contracting element in the kernel in order to reflect Levi membership. -/
theorem reflect_levi_in_parabolic (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A))
    (hk : ∀ u ∈ uniSubgroup k k c, u ∈ (kPointsPullHom (k := k) f).ker → u = 1)
    {y : WithConv (A →ₐ[k] k)} (hy : y ∈ parSubgroup k k c)
    (hl : kPointsPullHom (k := k) f y ∈ leviSubgroup k k (cocharPush f c)) : y ∈ leviSubgroup k k c := by
  obtain ⟨l,w,hl',hw,he⟩ := exists_levi_mul_unipotent c ((killsIdeal_parabolic_iff k _).mpr hy)
  rw [killsIdeal_levi_iff] at hl'
  rw [killsIdeal_unipotent_iff] at hw
  rw [he,map_mul] at hl
  have he' := (Subgroup.mul_mem_cancel_left _ (kPointsPullHom_mem_leviSubgroup_cocharPush f c hl')).mp hl
  have hw' := eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup _ he'
    (kPointsPullHom_mem_uniSubgroup_cocharPush f c hw)
  rw [he,hk w hw (MonoidHom.mem_ker.mpr hw'),mul_one]
  exact hl'

end Reflection

theorem rational_reflect (hQ : IsReductive k (Spec[k] (Geo B))) (hπ : DefinedMap F π)
    (hs : Function.Surjective (pull π)) {X H : Subgroup (Pt (Geo D))}
    (hk : ∀ c : Cocharacter k (Spec[k] (Geo D)), (∀ t, cocharEval c t ∈ X) →
      (pull π).ker ≤ leviSubgroup k k c)
    (huX : ∀ c : Cocharacter k (Spec[k] (Geo D)), (∀ t, cocharEval c t ∈ X) →
      uniSubgroup k k c ≤ X)
    (h : IsGCompletelyReducibleOver F ((H.map (pull π)).map
      (Spec.mapMulEquiv (R := k) (S := Geo B) (T := k)).toMonoidHom)) :
    RationalConjugacyTest F X H := by
  have := isReduced_of_isReductive hQ
  intro c hr hc hp
  have hp' : H.map (pull π) ≤ parSubgroup k k (cocharPush π c) := by
    rintro _ ⟨x,hx,rfl⟩
    exact kPointsPullHom_mem_parSubgroup_cocharPush π c (hp hx)
  obtain ⟨v,hv,_,hrv,hvx⟩ := (rational_absolute_test hQ _).mp h
    (cocharPush π c) (hπ.cochar hr) (fun _ => trivial) hp'
  obtain ⟨u,hu,rfl⟩ := lift_uni π hs c hv
  refine ⟨u,hu,huX c hc hu,hπ.descend_uni (hk c hc) hr hu hrv,fun x hx => ?_⟩
  have hup := (mem_parSubgroup_iff k k c u).mpr ((mem_uniSubgroup_iff k k c u).mp hu).1
  refine reflect_levi_in_parabolic π c
    (fun w hw hkw => eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c (hk c hc hkw) hw)
    (mul_mem (mul_mem (inv_mem hup) (hp hx)) hup) ?_
  rw [map_mul,map_mul,map_inv]
  exact hvx _ ⟨x,hx,rfl⟩

end AlgebraicGeometry.GroupScheme
