import AlgGroups.Structure.Kempf.SelfNormalising
import AlgGroups.Structure.Dynamic.ParabolicsInParabolic

/-!
# A Borel inside a parabolic contains its dynamic unipotent subgroup

In a connected reductive group the Borel is itself a parabolic.
In general restrict cocharacters to G° and use that B and U(c)
are both connected. This is the input needed for Lemma 2.4.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {B : Ideal A}

section Connected

variable [IsDomain A]

/-- In a connected reductive group, choose a regular cocharacter
and transport its parabolic by conjugacy of Borels. -/
theorem IsBorelIdeal.exists_dynamicParabolicIdeal (hB : IsBorelIdeal k A B)
    (hG : IsReductive k (Spec[k] A)) :
    ∃ d : Cocharacter k (Spec[k] A), dynamicParabolicIdeal k A d = B := by
  have := finiteType_of_isReductive hG
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  obtain ⟨w, hw⟩ := exists_isRegularCochar I hT.isTorus
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus w
  have hb := isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I hG hT c hc hw
  obtain ⟨g, hg⟩ := borelIdeals_conjugate hb hB
  exact ⟨cocharConj g c, (dynamicParabolicIdeal_cocharConj g c).trans hg⟩

theorem IsBorelIdeal.le_dynamicUnipotentIdeal_of_domain (hB : IsBorelIdeal k A B)
    (hG : IsReductive k (Spec[k] A)) (c : Cocharacter k (Spec[k] A))
    (h : dynamicParabolicIdeal k A c ≤ B) : B ≤ dynamicUnipotentIdeal k A c := by
  have := finiteType_of_isReductive hG
  have := isDomain_dynamicUnipotent c
  obtain ⟨d, rfl⟩ := hB.exists_dynamicParabolicIdeal hG
  apply le_of_forall_killsIdeal (k := k)
  exact fun _ => BMR.killsIdeal_parabolic_of_killsIdeal_unipotent hG c d
    (fun _ hg a ha => hg a (h ha))

end Connected

/-- The ideal form, including disconnected reductive groups. -/
theorem IsBorelIdeal.le_dynamicUnipotentIdeal (hB : IsBorelIdeal k A B)
    (hG : IsReductive k (Spec[k] A)) (c : Cocharacter k (Spec[k] A))
    (h : dynamicParabolicIdeal k A c ≤ B) : B ≤ dynamicUnipotentIdeal k A c := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  let J := identityComponentIdeal k A
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hred := isReductive_quotient_identityComponentIdeal hG
  have hc := cocharFactorsThrough_identityComponentIdeal' c
  have := hB.1
  have := (Ideal.Quotient.isDomain_iff_prime _).mp hB.2.1
  have hb := isBorelIdeal_map_mk_of_le J hB (identityComponentIdeal_le_of_isPrime B)
  have hm : B.map (Ideal.Quotient.mk J) ≤
      (dynamicUnipotentIdeal k A c).map (Ideal.Quotient.mk J) := by
    rw [map_mk_dynamicUnipotentIdeal J c hc]
    apply hb.le_dynamicUnipotentIdeal_of_domain hred
    rw [← map_mk_dynamicParabolicIdeal]
    exact Ideal.map_mono h
  have := (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_dynamicUnipotent c)
  have hu : J ≤ dynamicUnipotentIdeal k A c := identityComponentIdeal_le_of_isPrime _
  have he := Ideal.map_le_iff_le_comap.mp hm
  rwa [Ideal.comap_map_mk hu] at he

/-- The point form of the inclusion, for a Borel specified by a Hopf ideal. -/
theorem IsBorelIdeal.kills_of_mem_dynamicUnipotent (hB : IsBorelIdeal k A B)
    (hG : IsReductive k (Spec[k] A)) (c : Cocharacter k (Spec[k] A))
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A B g →
      Spec.mapMulEquiv g ∈ dynamicParabolic k A c)
    {g : WithConv (A →ₐ[k] k)} (hg : Spec.mapMulEquiv g ∈ dynamicUnipotent k A c) :
    KillsIdeal k A B g := by
  have := finiteType_of_isReductive hG
  have := hB.2.1
  have hp := le_of_forall_killsIdeal (k := k) (dynamicParabolicIdeal k A c) B
    fun x hx => (killsIdeal_parabolic_iff_mem _ _).mpr (h x hx)
  exact fun a ha => (killsIdeal_unipotent_iff_mem c _).mpr hg a
    (hB.le_dynamicUnipotentIdeal hG c hp ha)

/-- A Borel of any closed subgroup containing the reduced identity
component is a Borel of the whole group. -/
theorem IsBorelIdeal.comap_mk_of_le_identityComponentIdeal [Algebra.FiniteType k A]
    (J : Ideal A) [J.IsHopfIdeal k] (hJ : J ≤ identityComponentIdeal k A)
    {I : Ideal (A ⧸ J)} (hI : IsBorelIdeal k _ I) :
    IsBorelIdeal k A (I.comap (Ideal.Quotient.mk J)) := by
  obtain ⟨hIi, hId, hIs, hmax⟩ := hI
  obtain ⟨hB, e, -⟩ := comap_mk_hopfIdeal_properties (k := k) J I
  refine ⟨hB, Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom
    e.toAlgEquiv.injective, isSolvable_of_bialgEquiv e hIs, ?_⟩
  intro L _ hLd hLs hL
  have := (Ideal.Quotient.isDomain_iff_prime _).mp hLd
  have hj : J ≤ L := hJ.trans (identityComponentIdeal_le_of_isPrime _)
  obtain ⟨hM, f, -⟩ := map_mk_hopfIdeal_properties (k := k) J L hj
  have : IsDomain ((A ⧸ J) ⧸ L.map (Ideal.Quotient.mk J)) :=
    Function.Injective.isDomain f.toAlgEquiv.toRingEquiv.toRingHom f.toAlgEquiv.injective
  have he := hmax _ (isSolvable_of_bialgEquiv f hLs) (Ideal.map_le_iff_le_comap.mpr hL)
  rw [← he, Ideal.comap_map_mk hj]

/-- Every R-parabolic contains a Borel, with no connectedness assumption. -/
theorem exists_borel_in_dynamicParabolic (hG : IsReductive k (Spec[k] A))
    (c : Cocharacter k (Spec[k] A)) :
    ∃ B : Ideal A, IsBorelIdeal k A B ∧ dynamicParabolicIdeal k A c ≤ B := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  let J := identityComponentIdeal k A
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hc := cocharFactorsThrough_identityComponentIdeal' c
  obtain ⟨I, hI, hi⟩ := exists_isBorelIdeal_dynamicParabolicIdeal_le (k := k) (A := A ⧸ J)
    (isReductive_quotient_identityComponentIdeal hG) (cocharRestrict J c hc)
  refine ⟨_, hI.comap_mk_of_le_identityComponentIdeal J le_rfl, Ideal.map_le_iff_le_comap.mp ?_⟩
  rw [map_mk_dynamicParabolicIdeal J c hc]
  exact hi

end AlgebraicGeometry.GroupScheme
