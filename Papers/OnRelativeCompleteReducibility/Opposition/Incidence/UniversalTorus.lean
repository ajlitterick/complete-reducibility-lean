import Papers.OnRelativeCompleteReducibility.Opposition.Incidence.TorusRadical
import Papers.OnRelativeCompleteReducibility.Opposition.Incidence.TorusIncidence

/-!
# Which allowed parabolics share a maximal torus with every other one?

Precisely those containing the unipotent radical of the reduced
identity component of K. For the family over a relatively CR subgroup
H, replace K by its centraliser of H.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType k A]

/-- Test containment of the unipotent radical of a reduced closed
subgroup in an arbitrary point subgroup in the ambient coordinates. -/
theorem unipotentRadicalOfPoints_ofHopfIdeal_le_iff (J : Ideal A) [J.IsHopfIdeal k]
    [_root_.IsReduced (A ⧸ J)] :
    unipotentRadicalOfPoints ((ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k))
      ≤ P ↔
    ∀ g : WithConv ((A ⧸ J) →ₐ[k] k), KillsIdeal k (A ⧸ J) (unipotentRadicalIdeal k (A ⧸ J)) g →
      Spec.mapMulEquiv (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J) g) ∈ P := by
  let X := (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k)
  let f := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J)
  have hx (g : WithConv (A →ₐ[k] k)) :
      Spec.mapMulEquiv g ∈ unipotentRadicalOfPoints X ↔
        KillsIdeal k A (unipotentRadicalIdealOf (k := k) J) g := by
    rw [mem_unipotentRadicalOfPoints_iff]
    change g ∈ unipotentRadicalOf (killSubgroup (k := k) J) ↔ _
    rw [unipotentRadicalOf_killSubgroup, mem_killSubgroup_iff]
  constructor
  · exact fun h g hg => h ((hx (f g)).mpr fun a ha => hg (Ideal.Quotient.mk J a) ha)
  · intro h x hxt
    obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
    have hg := (hx g).mp hxt
    obtain ⟨y, rfl⟩ := exists_kPointsPullHom_mk_eq J (show KillsIdeal k A J g from
      fun a ha => hg a (le_unipotentRadicalIdealOf J ha))
    apply h y
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hg a hz

/-- The containment test in the identity component, applied to P(c). -/
theorem unipotentRadicalOfPoints_le_dynamicParabolic_iff (c : Cocharacter k K.carrier) :
    let J := K.identityComponentIdeal k A
    unipotentRadicalOfPoints ((K.identityComponent k A).pointsSubgroup (baseSpec k)) ≤
        dynamicParabolic k A (K.cocharacter k c) ↔
      ∀ g : WithConv ((A ⧸ J) →ₐ[k] k), KillsIdeal k (A ⧸ J) (unipotentRadicalIdeal k (A ⧸ J)) g →
        g ∈ parSubgroup k k (cocharRestrict J _ (cocharFactorsThrough_identityComponentIdeal K c)) := by
  let J := K.identityComponentIdeal k A
  refine (unipotentRadicalOfPoints_ofHopfIdeal_le_iff J).trans ?_
  simp only [J, mem_dynamicParabolic_mapMulEquiv_iff, mem_parSubgroup_cocharRestrict_iff]

/-- The image of any point of the reduced identity component belongs to K. -/
theorem ClosedSubgroupScheme.mem_of_identityComponent_point
    (K : ClosedSubgroupScheme (Spec[k] A))
    (g : WithConv ((A ⧸ K.identityComponentIdeal k A) →ₐ[k] k)) :
    Spec.mapMulEquiv (kPointsPullHom (k := k)
      (Bialgebra.Quotient.mkBialgHom (K.identityComponentIdeal k A)) g) ∈
        K.pointsSubgroup (baseSpec k) :=
  ClosedSubgroupScheme.pointsSubgroup_mono (K.identityComponent_le k A) _
    ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal (K.identityComponentIdeal k A) _).mpr
      (killsIdeal_kPointsPullHom_mk _ g))

/-- A parabolic sharing a maximal torus with every other allowed
parabolic contains the unipotent radical of K°. Only conjugates
by that radical enter the proof. -/
theorem IsRelativeRParabolic.unipotentRadical_le_of_forall_torus
    (hp : IsRelativeRParabolic k A K P)
    (h : ∀ Q, IsRelativeRParabolic k A K Q → ContainsMaxTorusOf k A K (P ⊓ Q)) :
    unipotentRadicalOfPoints ((K.identityComponent k A).pointsSubgroup (baseSpec k)) ≤ P := by
  obtain ⟨c, rfl⟩ := hp
  let J := K.identityComponentIdeal k A
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  let b := K.cocharacter k c
  have hc : CocharFactorsThrough J b := cocharFactorsThrough_identityComponentIdeal K c
  let e := cocharRestrict J b hc
  let f := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J)
  have hm (y : WithConv ((A ⧸ J) →ₐ[k] k)) :
      Spec.mapMulEquiv (f y) ∈ dynamicParabolic k A b ↔ y ∈ parSubgroup k k e :=
    (mem_dynamicParabolic_mapMulEquiv_iff k A b _).trans
      (mem_parSubgroup_cocharRestrict_iff J b hc y).symm
  apply (unipotentRadicalOfPoints_le_dynamicParabolic_iff c).mpr
  intro g hg
  obtain ⟨d, hd⟩ := K.exists_conjugate_cocharacter c (K.mem_of_identityComponent_point g)
  obtain ⟨I, hT, ht⟩ := h _ ⟨d, rfl⟩
  have hx (x : WithConv ((A ⧸ J) →ₐ[k] k)) (hxi : KillsIdeal k _ I x) :
      x ∈ parSubgroup k k e ∧ g⁻¹ * x * g ∈ parSubgroup k k e := by
    have hs := ht (f x) (fun a ha => hxi (Ideal.Quotient.mk J a) ha)
    refine ⟨(hm x).mp hs.1, (hm _).mp ?_⟩
    simp only [map_mul, map_inv]
    have hq : Spec.mapMulEquiv (f x) ∈ dynamicParabolic k A (K.cocharacter k d) := hs.2
    rw [hd, mem_dynamicParabolic_conj_iff] at hq
    exact hq
  obtain ⟨p, hp, hpe⟩ := exists_cocharConj_of_maxTorus_le (k := k) (A := A ⧸ J)
    (I := I) e hT (fun x hxi => (mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mpr (hx x hxi).1)
  apply mem_parSubgroup_of_unipotentRadical_conj e hg
    ((mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mp hp)
  exact fun t => (hx _ ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hpe t)).2

/-- Exactly those allowed parabolics containing the unipotent
radical of K° share a maximal torus of K° with every allowed
parabolic. No assumption of reductivity on either group. -/
theorem IsRelativeRParabolic.forall_torus_iff_unipotentRadical_le
    (hp : IsRelativeRParabolic k A K P) :
    (∀ Q, IsRelativeRParabolic k A K Q → ContainsMaxTorusOf k A K (P ⊓ Q)) ↔
      unipotentRadicalOfPoints ((K.identityComponent k A).pointsSubgroup (baseSpec k)) ≤ P := by
  refine ⟨hp.unipotentRadical_le_of_forall_torus, ?_⟩
  intro h Q hq
  apply (hp.containsMaxTorusOf_inf_iff_commuting hq).mpr
  obtain ⟨c, rfl⟩ := hp
  obtain ⟨d, rfl⟩ := hq
  let J := K.identityComponentIdeal k A
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hc := cocharFactorsThrough_identityComponentIdeal K c
  have hd := cocharFactorsThrough_identityComponentIdeal K d
  let f := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J)
  obtain ⟨p, hp, q, hq, he⟩ := exists_commuting_conjugates_of_unipotentRadical_le
    (k := k) (A := A ⧸ J) (cocharRestrict J _ hc) (cocharRestrict J _ hd)
    ((unipotentRadicalOfPoints_le_dynamicParabolic_iff c).mp h)
  obtain ⟨a, ha⟩ := K.exists_conjugate_cocharacter c (K.mem_of_identityComponent_point p)
  obtain ⟨b, hb⟩ := K.exists_conjugate_cocharacter d (K.mem_of_identityComponent_point q)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [ha]
    exact (dynamicParabolic_conj_of_mem k A _ ((mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mpr
      ((mem_parSubgroup_cocharRestrict_iff J _ hc p).mp hp))).symm
  · rw [hb]
    exact (dynamicParabolic_conj_of_mem k A _ ((mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mpr
      ((mem_parSubgroup_cocharRestrict_iff J _ hd q).mp hq))).symm
  · rw [ha, hb]
    apply CocharFactorsThrough.levi_symm
    change CocharFactorsThrough (dynamicLeviIdeal k A (cocharConj (f q) (K.cocharacter k d)))
      (cocharConj (f p) (K.cocharacter k c))
    simp only [cocharFactorsThrough_iff_forall_cocharEval, killsIdeal_dynamicLeviIdeal_iff_commute]
      at he ⊢
    intro s t
    have hst := congrArg f (he s t)
    simp only [f, cocharEval_cocharConj, map_mul, map_inv, kPointsPullHom_cocharEval_cocharRestrict]
      at hst ⊢
    exact hst

/-- Under relative complete reducibility, the maximal-torus
relation on allowed parabolics over H is unchanged on replacing
K by the centraliser of H. -/
theorem IsRelativelyGCompletelyReducible.containsMaxTorusOf_inf_iff_centralizer
    (hG : IsReductive k (Spec[k] A)) (h : IsRelativelyGCompletelyReducible k A K H)
    (hp : IsRelativeRParabolic k A K P) (hhp : H ≤ P)
    (hq : IsRelativeRParabolic k A K Q) (hhq : H ≤ Q) :
    ContainsMaxTorusOf k A K (P ⊓ Q) ↔
      ContainsMaxTorusOf k A (K.centralizerOfPoints H) (P ⊓ Q) := by
  have hD : ∀ R ∈ ({P, Q} : Set _), IsRelativeRParabolic k A K R := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro R (rfl | rfl)
    · exact hp
    · exact hq
  have ht := h.containsMaxTorusOf_sInf_iff_centralizer hG hD
  rw [sInf_insert, sInf_singleton] at ht
  exact ht (le_inf hhp hhq)

/-- One can test for a universal vertex of the minimal-parabolic
graph by just one subgroup containment. -/
theorem IsRelativelyGCompletelyReducible.forall_minimal_torus_iff_unipotentRadical_le
    (hG : IsReductive k (Spec[k] A)) (h : IsRelativelyGCompletelyReducible k A K H)
    (hp : IsRelativeRParabolic k A K P) (hhp : H ≤ P) :
    (∀ Q, IsMinimalRelativeOvergroup k A K H Q → ContainsMaxTorusOf k A K (P ⊓ Q)) ↔
      unipotentRadicalOfPoints
        (((K.centralizerOfPoints H).identityComponent k A).pointsSubgroup (baseSpec k)) ≤ P := by
  have := Algebra.FiniteType.isNoetherianRing k A
  have he := isRelativelyGCompletelyReducible_iff_parabolics_centralizerOfPoints.mp h
  rw [← ((he P).mpr ⟨hp, hhp⟩).forall_torus_iff_unipotentRadical_le]
  constructor
  · intro ht Q hQ
    obtain ⟨hq, hhq⟩ := (he Q).mp hQ
    obtain ⟨R, hr, hl⟩ := hq.exists_minimal_overgroup hhq
    exact (h.containsMaxTorusOf_inf_iff_centralizer hG hp hhp hq hhq).mp
      ((ht R hr).mono (inf_le_inf_left P hl))
  · intro ht Q hQ
    exact (h.containsMaxTorusOf_inf_iff_centralizer hG hp hhp hQ.1.1 hQ.1.2).mpr
      (ht Q ((he Q).mpr hQ.1))

end AlgebraicGeometry.GroupScheme
