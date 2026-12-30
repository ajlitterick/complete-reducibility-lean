import Papers.OnRelativeCompleteReducibility.Opposition.Intersection
import AlgGroups.Structure.Tori.CocharImage

/-!
# Choosing representatives in a specified maximal torus

If an allowed ambient parabolic contains a maximal torus of K, an
allowed representative can be taken in that torus. Conjugate inside
the parabolic of the reduced identity component of K. The conjugating
point also belongs to the ambient parabolic, so the latter is unchanged.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] {K : ClosedSubgroupScheme (Spec[k] A)}
  {P : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Conjugate into a specified maximal torus in the parabolic, using
a point of the same parabolic. -/
theorem exists_cocharConj_of_maxTorus_le [IsDomain A] (c : Cocharacter k (Spec[k] A))
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g →
      Spec.mapMulEquiv g ∈ dynamicParabolic k A c) :
    ∃ g : WithConv (A →ₐ[k] k), Spec.mapMulEquiv g ∈ dynamicParabolic k A c ∧
      CocharFactorsThrough I (cocharConj g c) := by
  let J := dynamicParabolicIdeal k A c
  have := hT.isHopfIdeal
  have := hT.isDomain
  have := isDomain_dynamicParabolic (k := k) (A := A) c
  have hle : J ≤ I := le_of_forall_killsIdeal (k := k) _ _ fun g hg =>
    (killsIdeal_parabolic_iff_mem c g).mpr (h g hg)
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj_of_le J c
    (cocharFactorsThrough_dynamicParabolicIdeal c) (hT.map_mk J hle)
  rw [Ideal.comap_map_mk hle] at hg
  exact ⟨_, (killsIdeal_parabolic_iff_mem c _).mp (killsIdeal_kPointsPullHom_mk J g), hg⟩

/-- In a connected affine algebraic group, a parabolic containing a
maximal torus can be represented by a cocharacter of that torus. -/
theorem IsRParabolic.exists_cocharacter_of_maxTorus_le [IsDomain A] (hP : IsRParabolic k A P)
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g → Spec.mapMulEquiv g ∈ P) :
    ∃ c : Cocharacter k (Spec[k] A), CocharFactorsThrough I c ∧ P = dynamicParabolic k A c := by
  obtain ⟨c, rfl⟩ := hP
  obtain ⟨g, hg, hc⟩ := exists_cocharConj_of_maxTorus_le c hT h
  exact ⟨_, hc, (dynamicParabolic_conj_of_mem k A c hg).symm⟩

/-- For a cocharacter in the connected subgroup defined by J, both
the target torus and the conjugating element may be taken there. -/
theorem exists_cocharConj_of_maxTorus_le_of_restrict
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough J c)
    {I : Ideal (A ⧸ J)} (hT : IsMaxTorusIdeal k (A ⧸ J) I)
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (I.comap (Ideal.Quotient.mk J)) g →
      Spec.mapMulEquiv g ∈ dynamicParabolic k A c) :
    ∃ g : WithConv (A →ₐ[k] k), KillsIdeal k A J g ∧
      Spec.mapMulEquiv g ∈ dynamicParabolic k A c ∧
      CocharFactorsThrough (I.comap (Ideal.Quotient.mk J)) (cocharConj g c) := by
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  let f := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)
  have ht (g : WithConv ((A ⧸ J) →ₐ[k] k)) :
      Spec.mapMulEquiv g ∈ dynamicParabolic k (A ⧸ J) (cocharRestrict J c hc) ↔
        Spec.mapMulEquiv (f g) ∈ dynamicParabolic k A c := by
    rw [mem_dynamicParabolic_mapMulEquiv_iff, mem_dynamicParabolic_mapMulEquiv_iff]
    exact mem_parSubgroup_cocharRestrict_iff J c hc g
  have hp (x : WithConv ((A ⧸ J) →ₐ[k] k)) (hx : KillsIdeal k _ I x) :
      Spec.mapMulEquiv x ∈ dynamicParabolic k (A ⧸ J) (cocharRestrict J c hc) := by
    apply (ht x).mpr
    apply h
    exact fun a ha => hx (Ideal.Quotient.mk J a) ha
  obtain ⟨g, hg, hcg⟩ := exists_cocharConj_of_maxTorus_le (k := k) (A := A ⧸ J)
    (I := I) (cocharRestrict J c hc) hT hp
  refine ⟨f g, killsIdeal_kPointsPullHom_mk J g, (ht g).mp hg, ?_⟩
  rw [cocharFactorsThrough_iff_forall_cocharEval] at hcg ⊢
  intro t
  have he : cocharEval (k := k) (cocharConj (f g) c) t =
      f (cocharEval (k := k) (cocharConj g (cocharRestrict J c hc)) t) := by
    dsimp only [f]
    rw [cocharEval_cocharConj, cocharEval_cocharConj, map_mul, map_mul, map_inv,
      kPointsPullHom_cocharEval_cocharRestrict]
  rw [he]
  exact fun a ha => hcg t (Ideal.Quotient.mk J a) ha

/-- If S is a maximal torus of K° contained in the allowed parabolic
P, there is a representative in S. The ideal of S in A is the preimage
of its ideal in the coordinate ring of K°. -/
theorem IsRelativeRParabolic.exists_cocharacter_of_maxTorus_le
    (hP : IsRelativeRParabolic k A K P) {I : Ideal (A ⧸ K.identityComponentIdeal k A)}
    (hT : IsMaxTorusIdeal k _ I)
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A
      (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A))) g → Spec.mapMulEquiv g ∈ P) :
    ∃ c : Cocharacter k K.carrier,
      CocharFactorsThrough (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A)))
        (K.cocharacter k c) ∧ P = dynamicParabolic k A (K.cocharacter k c) := by
  obtain ⟨c, rfl⟩ := hP
  let J := K.identityComponentIdeal k A
  obtain ⟨g, hJ, hg, hcg⟩ := exists_cocharConj_of_maxTorus_le_of_restrict J
    (K.cocharacter k c) (cocharFactorsThrough_identityComponentIdeal K c) hT h
  have hgK : Spec.mapMulEquiv g ∈ K.pointsSubgroup (baseSpec k) :=
    ClosedSubgroupScheme.pointsSubgroup_mono (K.identityComponent_le k A) _
      ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J g).mpr hJ)
  obtain ⟨x, hx⟩ := hgK
  have hx' : x ≫ K.incl = Spec.mapMulEquiv g := hx
  refine ⟨Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ x) c, ?_⟩
  rw [cocharacter_conj_point, hx']
  exact ⟨hcg, (dynamicParabolic_conj_of_mem k A _ hg).symm⟩

end AlgebraicGeometry.GroupScheme
