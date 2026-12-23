import CompleteReducibility.CitedLinearlyReductive
import CompleteReducibility.NormalCentralizerCR
import CompleteReducibility.SemidirectHopf
import CompleteReducibility.BialgEquivTransportCR

/-!
# Fixed points of linearly reductive groups and complete reducibility

Let `G = Spec A` be a reductive group over `k = k̄`, possibly disconnected, and `S = Spec B` an affine algebraic group which acts on `G` by automorphisms. Suppose
the rational modules of `S` are completely reducible. Let `H = C_G(S)°`.

* `isReductive_and_isGCompletelyReducible_iff_centralizerAction`: `H` is reductive, and a subgroup of `H` is `H`-completely reducible iff it is
  `G`-completely reducible.
* `centralizerLinearlyReductiveCR`: the named proposition `CentralizerLinearlyReductiveCR k A` holds (M. Bate, B. Martin, G. Röhrle, *A geometric approach to
  complete reducibility*, Invent. Math. 161 (2005), Corollary 3.21, and the remark after it).
* `closureIdentityIdeal_map_kPointsPullHom`, `isGCompletelyReducible_map_iff_of_surjective_normal`: transport along a closed embedding.

The proof applies `isGCompletelyReducible_normalCentralizer_iff` to the normal subgroup `G` of the semidirect product `G ⋊ S`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable {k : Type u} [Field k] [IsAlgClosed k]

section Embedding

variable {A D : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k D]
  (φ : D →ₐc[k] A) (hφ : Function.Surjective φ)

include hφ in
/-- The identity component of the closure is compatible with closed embeddings. -/
theorem closureIdentityIdeal_map_kPointsPullHom (Γ : Subgroup (WithConv (A →ₐ[k] k))) (a : D) :
    a ∈ closureIdentityIdeal (Γ.map (kPointsPullHom (k := k) φ)) ↔ φ a ∈ closureIdentityIdeal Γ := by
  set J := closureIdentityIdeal (Γ.map (kPointsPullHom (k := k) φ))
  have hker : RingHom.ker φ.toAlgHom.toRingHom ≤ J := fun b hb => vanishingIdeal_le_closureIdentityIdeal _ ((mem_vanishingIdeal_iff k D _ b).2 (by
    rintro _ ⟨x, -, rfl⟩
    change x.ofConv (φ b) = 0
    rw [show φ b = 0 from hb, map_zero]))
  constructor
  · intro ha
    have hle : J ≤ (closureIdentityIdeal Γ).comap φ.toAlgHom.toRingHom := by
      refine closureIdentityIdeal_le _ _ (fun b hb => ?_) (fun b hb => ?_)
      · refine vanishingIdeal_le_closureIdentityIdeal Γ ((mem_vanishingIdeal_iff k A _ _).2 fun x hx => ?_)
        exact (mem_vanishingIdeal_iff k D _ b).1 hb _ ⟨x, hx, rfl⟩
      · have h1 := killsIdeal_one (k := k) (closureIdentityIdeal Γ) (φ b) hb
        rw [← map_one (kPointsPullHom (k := k) φ)]
        exact h1
    exact hle ha
  · intro ha
    have hs : Function.Surjective φ.toAlgHom.toRingHom := hφ
    have hP : (J.map φ.toAlgHom.toRingHom).IsPrime := Ideal.map_isPrime_of_surjective hs hker
    have hle : closureIdentityIdeal Γ ≤ J.map φ.toAlgHom.toRingHom := by
      refine closureIdentityIdeal_le _ _ (fun b hb => ?_) (fun b hb => ?_)
      · obtain ⟨c, rfl⟩ := hφ b
        refine Ideal.mem_map_of_mem φ.toAlgHom.toRingHom (vanishingIdeal_le_closureIdentityIdeal _ ((mem_vanishingIdeal_iff k D _ c).2 ?_))
        rintro _ ⟨x, hx, rfl⟩
        exact (mem_vanishingIdeal_iff k A _ _).1 hb x hx
      · obtain ⟨c, hc, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hs).1 hb
        have h1 := killsIdeal_one (k := k) J c hc
        rw [← map_one (kPointsPullHom (k := k) φ)] at h1
        exact h1
    obtain ⟨c, hc, hca⟩ := (Ideal.mem_map_iff_of_surjective _ hs).1 (hle ha)
    have h2 : a - c ∈ J := hker (by
      rw [RingHom.mem_ker, map_sub, hca]
      exact sub_self _)
    have h3 := J.add_mem h2 hc
    rwa [sub_add_cancel] at h3

include hφ in
/-- Complete reducibility relative to a closed normal subgroup which is given by a surjection of Hopf algebras. -/
theorem isGCompletelyReducible_map_iff_of_surjective_normal [_root_.IsReduced A] (hred : IsReductive k ((Spec ↧D).asOver (Spec ↧k)))
    (hn : ∀ (g : WithConv (D →ₐ[k] k)) (y : WithConv (A →ₐ[k] k)), ∃ z, g * kPointsPullHom (k := k) φ y * g⁻¹ = kPointsPullHom (k := k) φ z)
    (Y : Subgroup (WithConv (A →ₐ[k] k))) :
    IsGCompletelyReducible k D ((Y.map (kPointsPullHom (k := k) φ)).map (Spec.mapMulEquiv (R := k) (S := D) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k A (Y.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  let K : Ideal D := RingHom.ker φ.toAlgHom.toRingHom
  have hKH : K.IsHopfIdeal k := isHopfIdeal_ker_bialgHom φ
  let e : (D ⧸ K) ≃ₐc[k] A := quotBialgEquivOfSurjective K φ hφ fun a => Iff.rfl
  have hKr : _root_.IsReduced (D ⧸ K) := isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  have hK : ∀ g : WithConv (D →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) K, g * n * g⁻¹ ∈ killSubgroup (k := k) K := by
    intro g n hx
    obtain ⟨y, rfl⟩ := exists_kPointsPullHom_eq_of_surj_of_forall (k := k) hφ (r := n) fun a ha => (mem_killSubgroup_iff _ _).1 hx a ha
    obtain ⟨z, hz⟩ := hn g y
    rw [hz, mem_killSubgroup_iff]
    intro a ha
    change z.ofConv (φ a) = 0
    rw [show φ a = 0 from ha, map_zero]
  have h1 := isGCompletelyReducible_map_pull_iff_of_isReductive_of_normal K hred hK (Y.map (kPointsPullHom (k := k) e.toBialgHom))
  have h2 : (Y.map (kPointsPullHom (k := k) e.toBialgHom)).map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K)) =
      Y.map (kPointsPullHom (k := k) φ) := by
    rw [Subgroup.map_map]
    rfl
  rw [h2] at h1
  exact h1.trans (isGCompletelyReducible_map_kPointsPullHom_iff e Y)

end Embedding

section Action

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B]
  {α : A →ₐ[k] B ⊗[k] A} (hα : IsActionByAutomorphisms α)

private lemma ker_semiInl_isHopfIdeal [_root_.IsReduced A] : (RingHom.ker (semiInl hα).toAlgHom.toRingHom).IsHopfIdeal k := isHopfIdeal_ker_bialgHom _

private lemma mem_ker_semiInl_iff [_root_.IsReduced A] (g : WithConv (A →ₐ[k] k)) (s : WithConv (B →ₐ[k] k)) :
    haveI := ker_semiInl_isHopfIdeal hα
    semiPt hα g s ∈ killSubgroup (k := k) (RingHom.ker (semiInl hα).toAlgHom.toRingHom) ↔ s = 1 := by
  have := ker_semiInl_isHopfIdeal hα
  rw [mem_killSubgroup_iff]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_kPointsPullHom_eq_of_surj_of_forall (k := k) (semiInl_surjective hα) (r := semiPt hα g s) fun a ha => h a ha
    rw [kPointsPullHom_semiInl] at hy
    exact (semiPt_injective hα hy).2.symm
  · rintro rfl a ha
    rw [← kPointsPullHom_semiInl]
    change g.ofConv (semiInl hα a) = 0
    rw [show semiInl hα a = 0 from ha, map_zero]

private lemma semi_conj [_root_.IsReduced A] (g : WithConv (SemidirectRing hα →ₐ[k] k)) (y : WithConv (A →ₐ[k] k)) :
    ∃ z, g * semiPt hα y 1 * g⁻¹ = semiPt hα z 1 := by
  obtain ⟨z, t, h⟩ := exists_semiPt hα (g * semiPt hα y 1 * g⁻¹)
  have h1 := congrArg (kPointsPullHom (k := k) (semiProj hα)) h
  rw [map_mul, map_mul, map_inv, kPointsPullHom_semiProj, kPointsPullHom_semiProj, mul_one, mul_inv_cancel] at h1
  exact ⟨z, by rw [h, ← h1]⟩

/-- `C_G(S)` in the semidirect product. -/
private lemma normalCentralizer_semi [_root_.IsReduced A] :
    haveI := ker_semiInl_isHopfIdeal hα
    normalCentralizer (RingHom.ker (semiInl hα).toAlgHom.toRingHom) (semiInr hα) = (fixedPtsAction hα).map (kPointsPullHom (k := k) (semiInl hα)) := by
  have := ker_semiInl_isHopfIdeal hα
  ext x
  obtain ⟨g, s, rfl⟩ := exists_semiPt hα x
  have key : ∀ t, semiPt hα 1 t * semiPt hα g 1 = semiPt hα g 1 * semiPt hα 1 t ↔ actPt α t g = g := fun t => by
    rw [semiPt_mul, semiPt_mul, hα.one_act, one_mul, mul_one, mul_one, one_mul]
    exact ⟨fun h => (semiPt_injective hα h).1, fun h => by rw [h]⟩
  rw [normalCentralizer, Subgroup.mem_inf, mem_ker_semiInl_iff, Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨g, (mem_fixedPtsAction_iff hα g).2 fun t => (key t).1 (h _ ⟨t, kPointsPullHom_semiInr hα t⟩), kPointsPullHom_semiInl hα g⟩
  · rintro ⟨g', hg', h⟩
    rw [kPointsPullHom_semiInl] at h
    obtain ⟨rfl, rfl⟩ := semiPt_injective hα h
    refine ⟨rfl, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [kPointsPullHom_semiInr]
    exact (key t).2 ((mem_fixedPtsAction_iff hα g').1 hg' t)

/-- **Centralisers of linearly reductive groups.** Let `S = Spec B` act by automorphisms on the reductive group `G = Spec A`, possibly disconnected, and suppose
that the rational modules of `S` are completely reducible. Let `H = C_G(S)°`. Then `H` is reductive, and a subgroup of `H` is `H`-completely reducible iff it is
`G`-completely reducible. -/
theorem isReductive_and_isGCompletelyReducible_iff_centralizerAction (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hB : HasComplements (k := k) B) :
    IsReductive k ((Spec ↧(A ⧸ centralizerActionIdentityIdeal hα)).asOver (Spec ↧k)) ∧
      ∀ X : Subgroup (WithConv ((A ⧸ centralizerActionIdentityIdeal hα) →ₐ[k] k)),
        IsGCompletelyReducible k (A ⧸ centralizerActionIdentityIdeal hα)
            (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ centralizerActionIdentityIdeal hα) (T := k)).toMonoidHom) ↔
          IsGCompletelyReducible k A ((X.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (centralizerActionIdentityIdeal hα)))).map
            (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have _ := isReduced_of_isReductive hred
  have hD := isReductive_semidirect hα hred (isReductive_of_hasComplements hB)
  have := ker_semiInl_isHopfIdeal hα
  set K : Ideal (SemidirectRing hα) := RingHom.ker (semiInl hα).toAlgHom.toRingHom
  have hK : ∀ g : WithConv (SemidirectRing hα →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) K, g * n * g⁻¹ ∈ killSubgroup (k := k) K := by
    intro g n hn
    obtain ⟨y, t, rfl⟩ := exists_semiPt hα n
    obtain rfl := (mem_ker_semiInl_iff hα y t).1 hn
    obtain ⟨z, hz⟩ := semi_conj hα g y
    rw [hz]
    exact (mem_ker_semiInl_iff hα z 1).2 rfl
  let J := closureIdentityIdeal (normalCentralizer K (semiInr hα))
  let I := centralizerActionIdentityIdeal hα
  have hJI : ∀ a, a ∈ J ↔ semiInl hα a ∈ I := fun a => by
    change a ∈ closureIdentityIdeal (normalCentralizer K (semiInr hα)) ↔ _
    rw [normalCentralizer_semi hα]
    exact closureIdentityIdeal_map_kPointsPullHom (semiInl hα) (semiInl_surjective hα) _ a
  let e : (SemidirectRing hα ⧸ J) ≃ₐc[k] (A ⧸ I) := quotBialgEquivOfSurjective J ((Bialgebra.Quotient.mkBialgHom (R := k) I).comp (semiInl hα))
    (Ideal.Quotient.mk_surjective.comp (semiInl_surjective hα)) fun a => Ideal.Quotient.eq_zero_iff_mem.trans (hJI a).symm
  refine ⟨isReductive_of_bialgEquiv e.symm (isReductive_normalCentralizer hD K hK hB (semiInr hα)), fun X => ?_⟩
  have h1 := isGCompletelyReducible_normalCentralizer_iff hD K hK hB (semiInr hα) (X.map (kPointsPullHom (k := k) e.toBialgHom))
  have h2 := isGCompletelyReducible_map_kPointsPullHom_iff e X
  have h3 := isGCompletelyReducible_map_iff_of_surjective_normal (semiInl hα) (semiInl_surjective hα) hD (fun g y => by
    obtain ⟨z, hz⟩ := semi_conj hα g y
    exact ⟨z, by rw [kPointsPullHom_semiInl, kPointsPullHom_semiInl, hz]⟩) (X.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)))
  have h4 : (X.map (kPointsPullHom (k := k) e.toBialgHom)).map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)) =
      (X.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I))).map (kPointsPullHom (k := k) (semiInl hα)) := by
    rw [Subgroup.map_map, Subgroup.map_map]
    rfl
  rw [← h4] at h3
  exact h2.symm.trans (h1.trans h3)

variable (k) in
/-- The named proposition `CentralizerLinearlyReductiveCR k A` holds, so it can always be discharged. -/
theorem centralizerLinearlyReductiveCR (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] :
    CentralizerLinearlyReductiveCR k A := fun hred _ _ _ _ _ hB _ hα =>
  have h := isReductive_and_isGCompletelyReducible_iff_centralizerAction hα hred hB.hasComplements
  ⟨h.1, fun X _ => h.2 X⟩

end Action

end GroupScheme
end AlgebraicGeometry
