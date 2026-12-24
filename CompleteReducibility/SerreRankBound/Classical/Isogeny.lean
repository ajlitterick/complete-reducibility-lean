/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.IsogenyCommutingCR
import CompleteReducibility.SimpleFactorCR

/-!
# Groups in which all connected reductive subgroups are completely reducible

Let `G = Spec A` be a connected reductive group. The proposition `ReductiveSubgroupsGCR k A` says that all connected reductive subgroups of `G` are `G`-completely reducible.

* `isReductive_quotient_of_range`, `isReductive_of_range`: a connected closed subgroup `X` which is the image of a homomorphism `H → G` is reductive if `H` is reductive.
  If the kernel is finite, the converse holds.
* `ReductiveSubgroupsGCR.of_isogeny`, `ReductiveSubgroupsGCR.of_isogeny'`: the property is invariant under isogenies.
* `exists_common_cover`: two semisimple groups of the same Dynkin type have a common cover, with finite kernels.
* `ReductiveSubgroupsGCR.of_sameType`: for semisimple groups the property depends only on the Dynkin type.
* `ReductiveSubgroupsGCR.of_simpleFactors`: the property holds for `G` if it holds for all simple factors of `G`.

The results on complete reducibility behind this are M. Bate, B. Martin and G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005), Lemma 2.12
(isogenies) and *Complete reducibility and commuting subgroups*, J. reine angew. Math. 621 (2008), Lemma 4.2 (simple factors). The same reductions for products of commuting
subgroups are in `CompleteReducibility.IsogenyCommutingCR` and `CompleteReducibility.SimpleFactorCR`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Images and reductivity -/

omit [IsAlgClosed k] in
/-- The image of the closed subgroup `Spec (B ⧸ K)` of `Spec B` under a homomorphism `Spec B → Spec A`. -/
theorem range_kPointsPullHom_mk_comp {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] (f : A →ₐc[k] B) (K : Ideal B)
    [K.IsHopfIdeal k] : (kPointsPullHom (k := k) ((Bialgebra.Quotient.mkBialgHom (R := k) K).comp f)).range =
      (killSubgroup (k := k) K).map (kPointsPullHom (k := k) f) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (mem_killSubgroup_iff _ _).2 (killsIdeal_kPointsPullHom_mk K y), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := exists_kPointsPullHom_mk_eq K ((mem_killSubgroup_iff _ _).1 hy)
    exact ⟨z, rfl⟩

section Range

variable {A D : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k D] [IsDomain D]
  (q : A →ₐc[k] D) {K : Ideal A} [K.IsHopfIdeal k] [K.IsPrime]

/-- A homomorphism `Spec D → Spec A` with image `X = Spec (A ⧸ K)` comes from an injective map `A ⧸ K → D`. -/
theorem exists_injective_of_range (h : (kPointsPullHom (k := k) q).range = killSubgroup (k := k) K) :
    ∃ g : (A ⧸ K) →ₐc[k] D, Function.Injective g ∧ g.comp (Bialgebra.Quotient.mkBialgHom (R := k) K) = q := by
  have : IsDomain (A ⧸ K) := Ideal.Quotient.isDomain K
  have hK : ∀ a, a ∈ K ↔ q a = 0 := fun a => by
    constructor
    · intro ha
      refine eq_zero_of_forall_ofConv (k := k) fun g => ?_
      exact (mem_killSubgroup_iff K _).1 (h ▸ ⟨g, rfl⟩ : kPointsPullHom (k := k) q g ∈ killSubgroup (k := k) K) a ha
    · intro ha
      rw [← vanishingIdeal_killSubgroup (k := k) K, ← h, mem_vanishingIdeal_iff]
      rintro _ ⟨g, rfl⟩
      change g.ofConv (q a) = 0
      rw [ha, map_zero]
  refine ⟨quotLiftBialgHom K q fun a ha => (hK a).1 ha, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hK a).2 hx)
  · ext a; rfl

/-- The image of a connected reductive group is reductive. -/
theorem isReductive_quotient_of_range (h : (kPointsPullHom (k := k) q).range = killSubgroup (k := k) K) (hD : IsReductive k (Spec[k] D)) :
    IsReductive k (Spec[k] (A ⧸ K)) := by
  have : IsDomain (A ⧸ K) := Ideal.Quotient.isDomain K
  obtain ⟨g, hg, -⟩ := exists_injective_of_range q h
  exact isReductive_of_surjective_kPointsPullHom hD g (kPointsPullHom_surjective_of_injective g hg)

/-- If a connected group maps onto a reductive group with finite kernel, it is reductive. -/
theorem isReductive_of_range (h : (kPointsPullHom (k := k) q).range = killSubgroup (k := k) K)
    (hfin : ((kPointsPullHom (k := k) q).ker : Set (WithConv (D →ₐ[k] k))).Finite) (hK : IsReductive k (Spec[k] (A ⧸ K))) : IsReductive k (Spec[k] D) := by
  have : IsDomain (A ⧸ K) := Ideal.Quotient.isDomain K
  obtain ⟨g, hg, rfl⟩ := exists_injective_of_range q h
  refine isReductive_of_finite_ker hK g hg (hfin.subset fun y hy => ?_)
  change kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K) (kPointsPullHom (k := k) g y) = 1
  rw [show kPointsPullHom (k := k) g y = 1 from hy, map_one]

end Range

/-! ### The property -/

/-- **All connected reductive subgroups of `Spec A` are completely reducible.** -/
def ReductiveSubgroupsGCR (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A] : Prop :=
  ∀ (K : Ideal A) [K.IsHopfIdeal k] [K.IsPrime], IsReductive k (Spec[k] (A ⧸ K)) →
    IsGCompletelyReducible k A ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)

namespace ReductiveSubgroupsGCR

/-- The property for a subgroup which is given by its points. -/
theorem apply_points {A : Type u} [CommRing A] [HopfAlgebra k A] (h : ReductiveSubgroupsGCR k A) {Y : Subgroup (WithConv (A →ₐ[k] k))}
    (hY : IsConnectedClosedPoints Y) (hYr : IsReductive k (Spec[k] (A ⧸ vanishingIdeal k A Y))) :
    IsGCompletelyReducible k A (Y.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have := hY.2
  have h1 := h (vanishingIdeal k A Y) hYr
  rwa [killSubgroup_vanishingIdeal_eq hY.1] at h1

/-- The property for the image of a closed immersion `Spec C → Spec A`. -/
theorem apply_imagePoints {A C : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [CommRing C] [HopfAlgebra k C] [IsDomain C]
    (h : ReductiveSubgroupsGCR k A) {f : A →ₐc[k] C} (hf : Function.Surjective f) (hC : IsReductive k (Spec[k] C)) :
    IsGCompletelyReducible k A (imagePoints k f ⊤) := by
  have : Algebra.FiniteType k C := Algebra.FiniteType.of_surjective f.toAlgHom hf
  have h0 : vanishingIdeal k C (⊤ : Subgroup (WithConv (C →ₐ[k] k))) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_forall_ofConv (k := k) fun g => (mem_vanishingIdeal_iff k C _ _).1 ha g trivial
  have hY := isConnectedClosedPoints_map_pullHom_of_surjective f hf ⊤ ⟨fun _ _ => trivial, h0 ▸ Ideal.isPrime_bot⟩
  have := hY.2
  refine h.apply_points hY (isReductive_quotient_of_range f ?_ hC)
  rw [killSubgroup_vanishingIdeal_eq hY.1, MonoidHom.range_eq_map]

section Isogeny

variable {A A' : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A'] (f : A →ₐc[k] A')
  (hf : Function.Injective f) (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite)
  (hred : IsReductive k (Spec[k] A)) (hred' : IsReductive k (Spec[k] A'))

include hf hfin hred hred'

/-- The property passes from the target of an isogeny to the source. -/
theorem of_isogeny (h : ReductiveSubgroupsGCR k A) : ReductiveSubgroupsGCR k A' := by
  intro K' _ _ hK'
  have : IsDomain (A' ⧸ K') := Ideal.Quotient.isDomain K'
  obtain ⟨K, _, _, hK⟩ := exists_ideal_map_killSubgroup f K'
  rw [← isGCompletelyReducible_map_iff_of_finite_ker hred' f hf hfin hred, ← hK]
  refine h K (isReductive_quotient_of_range ((Bialgebra.Quotient.mkBialgHom (R := k) K').comp f) ?_ hK')
  rw [hK, range_kPointsPullHom_mk_comp]

/-- The property passes from the source of an isogeny to the target. -/
theorem of_isogeny' (h : ReductiveSubgroupsGCR k A') : ReductiveSubgroupsGCR k A := by
  intro K _ _ hK
  set K' := closureIdentityIdeal ((killSubgroup (k := k) K).comap (kPointsPullHom (k := k) f))
  have hd := isDomain_closureIdentityIdeal ((killSubgroup (k := k) K).comap (kPointsPullHom (k := k) f))
  have : K'.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 hd
  have hm : (killSubgroup (k := k) K').map (kPointsPullHom (k := k) f) = killSubgroup (k := k) K :=
    map_identity_preimage f hf (isConnectedClosedPoints_killSubgroup K)
  rw [← hm, isGCompletelyReducible_map_iff_of_finite_ker hred' f hf hfin hred]
  exact h K' (isReductive_of_range ((Bialgebra.Quotient.mkBialgHom (R := k) K').comp f) ((range_kPointsPullHom_mk_comp f K').trans hm)
    (Set.Finite.preimage (f := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K')) (kPointsPullHom_mk_injective K').injOn hfin) hK)

end Isogeny

end ReductiveSubgroupsGCR

/-! ### Semisimple groups of the same type -/

section Type'

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]

/-- The kernel of a central isogeny is finite. -/
theorem IsCentralIsogenyData.finite_ker {f : A →ₐc[k] B} {hred : IsReductive k (Spec[k] A)} {hred' : IsReductive k (Spec[k] B)}
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {I' : Ideal B} [I'.IsHopfIdeal k] [IsDomain (B ⧸ I')] {hT : IsMaxTorusIdeal k A I}
    {hT' : IsMaxTorusIdeal k B I'} {hle : I ≤ I'.comap f} (h : IsCentralIsogenyData f I I' hred hred' hT hT' hle) :
    ((kPointsPullHom (k := k) f).ker : Set (WithConv (B →ₐ[k] k))).Finite :=
  finite_ker_of_algDim_eq_zero f (h.isRootIsogeny.algDim_ker (centraliserIdeal_maximalTorus_eq_self hred I hT)
    (centraliserIdeal_maximalTorus_eq_self hred' I' hT'))

/-- **Two semisimple groups of the same Dynkin type have a common cover**: a connected reductive group which maps onto both, with finite kernels. -/
theorem exists_common_cover {t : SimpleDynkinType} {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I} (hss : IsSemisimpleGroup I hred hT) (ht : IsOfDynkinType I hred hT t)
    {J : Ideal B} [J.IsHopfIdeal k] [IsDomain (B ⧸ J)] {hred' : IsReductive k (Spec[k] B)} {hT' : IsMaxTorusIdeal k B J}
    (hss' : IsSemisimpleGroup J hred' hT') (ht' : IsOfDynkinType J hred' hT' t) :
    ∃ (C : Type u) (_ : CommRing C) (_ : HopfAlgebra k C) (_ : Algebra.FiniteType k C) (_ : IsDomain C) (_ : IsReductive k (Spec[k] C))
      (f : A →ₐc[k] C) (g : B →ₐc[k] C), Function.Injective f ∧ ((kPointsPullHom (k := k) f).ker : Set (WithConv (C →ₐ[k] k))).Finite ∧
        Function.Injective g ∧ ((kPointsPullHom (k := k) g).ker : Set (WithConv (C →ₐ[k] k))).Finite := by
  obtain ⟨A₁, _, _, _, _, r₁, I₁, _, _, T₁, f₁, _, h₁⟩ := centralIsogenyFromSimplyConnected (k := k) A hred I hT hss
  obtain ⟨B₁, _, _, _, _, s₁, J₁, _, _, S₁, g₁, _, h₂⟩ := centralIsogenyFromSimplyConnected (k := k) B hred' J hT' hss'
  obtain ⟨e, -⟩ := isomorphismTheoremSC k A₁ B₁ r₁ s₁ I₁ J₁ T₁ S₁ t h₁.2.2.1 (h₁.isOfDynkinType ht) h₂.2.2.1 (h₂.isOfDynkinType ht')
  have he : Function.Injective (kPointsPullHom (k := k) e.toBialgHom) := injective_kPointsPullHom_of_surjective (k := k) (p := e.toBialgHom) e.surjective
  exact ⟨B₁, _, _, inferInstance, inferInstance, s₁, e.toBialgHom.comp f₁, g₁, e.injective.comp h₁.2.1,
    Set.Finite.preimage (f := kPointsPullHom (k := k) e.toBialgHom) he.injOn h₁.finite_ker, h₂.2.1, h₂.finite_ker⟩

/-- **For semisimple groups the property depends only on the Dynkin type.** -/
theorem ReductiveSubgroupsGCR.of_sameType {t : SimpleDynkinType} {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I} (hss : IsSemisimpleGroup I hred hT) (ht : IsOfDynkinType I hred hT t)
    {J : Ideal B} [J.IsHopfIdeal k] [IsDomain (B ⧸ J)] {hred' : IsReductive k (Spec[k] B)} {hT' : IsMaxTorusIdeal k B J}
    (hss' : IsSemisimpleGroup J hred' hT') (ht' : IsOfDynkinType J hred' hT' t) (h : ReductiveSubgroupsGCR k A) : ReductiveSubgroupsGCR k B := by
  obtain ⟨C, _, _, _, _, hC, f, g, hf, hf', hg, hg'⟩ := exists_common_cover hss ht hss' ht'
  exact (h.of_isogeny f hf hf' hred hC).of_isogeny' g hg hg' hred' hC

/-! ### Simple factors -/

/-- **Reduction to simple factors.** If all connected reductive subgroups of the simple factors of `G` are completely reducible, the same holds for `G`. -/
theorem ReductiveSubgroupsGCR.of_simpleFactors (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hred : IsReductive k (Spec[k] A))
    (hT : IsMaxTorusIdeal k A I) (h : ∀ C : GroupRootComponent I hred hT, ReductiveSubgroupsGCR k (A ⧸ simpleFactorIdeal I hred hT C)) :
    ReductiveSubgroupsGCR k A := by
  intro K _ _ hK
  have : IsDomain (A ⧸ K) := Ideal.Quotient.isDomain K
  refine (productCRViaIsogeny k A hred I hT K hK).mpr fun C => ?_
  obtain ⟨P, _, _, hP⟩ := exists_ideal_connectedProjectionInFactor I hred hT C (killSubgroup (k := k) K)
  rw [← hP]
  have hv : vanishingIdeal k A (killSubgroup (k := k) K) = K := vanishingIdeal_killSubgroup K
  have : IsDomain (A ⧸ vanishingIdeal k A (killSubgroup (k := k) K)) := hv.symm ▸ inferInstance
  refine h C P (isReductive_quotient_of_range (connectedProjectionQuotHom I hred hT C (killSubgroup (k := k) K)) ?_
    (isReductive_connectedProjection I hred hT C ((isReductive_quotient_of_eq K _ hv.symm ⟨inferInstance, hK⟩).2)))
  rw [hP, MonoidHom.range_eq_map]; exact map_top_connectedProjectionQuotHom I hred hT C _

end Type'

end GroupScheme
end AlgebraicGeometry
