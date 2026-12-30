import Papers.OnRelativeCompleteReducibility.Parabolics.MinimalParabolic
import AlgGroups.Structure.Dynamic.OpenCellFactorization

/-!
# A single minimal opposition test

For reductive G and K a subgroup H is relatively completely reducible
iff some minimal allowed parabolic over H has a signed partner over H.
It suffices in fact that this parabolic have commuting representatives
with every allowed parabolic over H.

Given P(c) minimal and a commuting P(d), minimality forces L(c) ≤ L(d).
Factor a given conjugator for the first Levi inside K as a product in
P(d) P(−d). The first factor is already a conjugator for the second.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- A reduced Hopf quotient with exactly the given k-points.
No claim about equality of the subgroup schemes is made. -/
theorem ClosedSubgroupScheme.exists_reduced_ideal_points (K : ClosedSubgroupScheme (Spec[k] A)) :
    ∃ (I : Ideal A) (_ : I.IsHopfIdeal k), _root_.IsReduced (A ⧸ I) ∧
      (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) =
        K.pointsSubgroup (baseSpec k) := by
  let I := vanishingIdeal k A ((K.pointsSubgroup (baseSpec k)).comap
    (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom)
  refine ⟨I, inferInstance, inferInstance, ?_⟩
  obtain ⟨J, hJ, h₁, h₂⟩ := K.exists_ofHopfIdeal_equiv
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  constructor
  · intro hx
    apply ClosedSubgroupScheme.pointsSubgroup_mono h₂
    apply (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J g).mpr
    exact fun a ha => (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g).mp hx a
      (fun y hy => (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J y).mp
        (ClosedSubgroupScheme.pointsSubgroup_mono h₁ _ hy) a ha)
  · exact fun hx => (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g).mpr
      (fun _ ha => ha g hx)

variable [IsAlgClosed k]

/-- Factor inside K, even if K itself is nonreduced. The order is
chosen for use on a conjugator u with u⁻¹ H u inside a Levi. -/
theorem exists_relative_cell_factorization [Algebra.FiniteType k A]
    (c d : Cocharacter k K.carrier)
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d))
    {u : Points (Spec[k] A) (baseSpec k)}
    (hk : u ∈ K.pointsSubgroup (baseSpec k)) (hu : u ∈ dynamicUnipotent k A (K.cocharacter k c)) :
    ∃ a ∈ K.pointsSubgroup (baseSpec k), a ∈ dynamicParabolic k A (K.cocharacter k d) ∧
      ∃ b ∈ K.pointsSubgroup (baseSpec k), b ∈ dynamicParabolic k A (K.cocharacter k d).neg ∧
        u = a * b := by
  obtain ⟨J, hJ, hred, he⟩ := K.exists_reduced_ideal_points
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hf (e : Cocharacter k K.carrier) : CocharFactorsThrough J (K.cocharacter k e) := by
    apply (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr
    intro t
    exact (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J _).mp
      (he.ge (mapMulEquiv_cocharEval_mem K e t))
  let f := hopfQuotientPoints (k := k) J
  have hr : f.range = K.pointsSubgroup (baseSpec k) := (hopfQuotientPoints_range J).trans he
  obtain ⟨x, rfl⟩ := hr.ge hk
  have hx : x ∈ dynamicUnipotent k (A ⧸ J) (cocharRestrict J _ (hf c)) := by
    rw [← comap_dynamicUnipotent]
    exact hu
  have hdc := (cocharFactorsThrough_dynamicLevi_cocharRestrict_iff J (hf d) (hf c)).mpr hd.levi_symm
  obtain ⟨b, hb, a, ha, hx'⟩ := dynamicUnipotent_exists_cell_factorization _ _ hdc (inv_mem hx)
  have hmem (z) : f z ∈ K.pointsSubgroup (baseSpec k) := hr.le ⟨z, rfl⟩
  refine ⟨(f a)⁻¹, inv_mem (hmem _), inv_mem ?_, (f b)⁻¹, inv_mem (hmem _), inv_mem ?_, ?_⟩
  · rw [← comap_dynamicParabolic] at ha
    exact ha
  · have hb' := dynamicUnipotent_le_dynamicParabolic _ _ _ hb
    rw [← cocharRestrict_neg J _ (hf d), ← comap_dynamicParabolic] at hb'
    exact hb'
  · rw [← mul_inv_rev, ← map_mul, ← hx', map_inv, inv_inv]

/-- Send a Levi witness from a minimal P over H to any Q over H
sharing a maximal torus of K° with P. -/
theorem IsMinimalRelativeOvergroup.transfer [Algebra.FiniteType k A]
    (hG : IsReductive k (Spec[k] A)) (hm : IsMinimalRelativeOvergroup k A K H P)
    (hl : HasRelativeLeviContaining k A K P H)
    (hq : IsRelativeRParabolic k A K Q) (hh : H ≤ Q)
    (ht : ContainsMaxTorusOf k A K (P ⊓ Q)) :
    HasRelativeLeviContaining k A K Q H := by
  obtain ⟨c, d, rfl, rfl, hd⟩ := (hl.isRelativeRParabolic.containsMaxTorusOf_inf_iff_commuting
    hq).mp ht
  have hL : dynamicLevi k A (K.cocharacter k c) ≤ dynamicLevi k A (K.cocharacter k d) := by
    rw [← dynamicLeviScheme_pointsSubgroup]
    apply le_dynamicLevi_of_reductive_of_cocharFactorsThrough _
      (isReductive_dynamicLevi_of_isReductive hG _) _ hd
    rw [show ClosedSubgroupScheme.ofHopfIdeal k A (dynamicLeviIdeal k A (K.cocharacter k c)) =
      dynamicLeviScheme k A (K.cocharacter k c) from rfl, dynamicLeviScheme_pointsSubgroup]
    exact hm.levi_le_of_commute hd hh
  obtain ⟨u, huk, hu, huL⟩ := hl.exists_conjugator hG
  obtain ⟨a, hak, ha, b, -, hb, rfl⟩ := exists_relative_cell_factorization c d hd huk hu
  apply hasRelativeLeviContaining_of_conj d hak ha
  intro x hx
  rw [← dynamicParabolic_inter_neg]
  have hpos := mul_mem (mul_mem (inv_mem ha) (hh hx)) ha
  refine ⟨hpos, ?_⟩
  have hneg := ((le_dynamicLevi_iff _).mp hL).2 (huL x hx)
  have he := mul_mem (mul_mem hb hneg) (inv_mem hb)
  rwa [show a⁻¹ * x * a = b * ((a * b)⁻¹ * x * (a * b)) * b⁻¹ by group]

/-- A single minimal witness suffices provided that P shares a maximal
torus of K° with every allowed Q over H. No reductivity of K is needed. -/
theorem IsMinimalRelativeOvergroup.relativeCR_of_partner [Algebra.FiniteType k A]
    (hG : IsReductive k (Spec[k] A)) (hm : IsMinimalRelativeOvergroup k A K H P)
    (hs : ∃ S, IsRelativeParabolicPartner k A K P S ∧ H ≤ S)
    (ht : ∀ Q, IsRelativeRParabolic k A K Q → H ≤ Q → ContainsMaxTorusOf k A K (P ⊓ Q)) :
    IsRelativelyGCompletelyReducible k A K H := by
  have hl := (hasRelativeLeviContaining_iff_exists_partner hm.1.2).mpr hs
  rw [isRelativelyGCompletelyReducible_iff_exists_partner]
  intro Q hq hh
  exact (hasRelativeLeviContaining_iff_exists_partner hh).mp
    (hm.transfer hG hl hq hh (ht Q hq hh))

/-- One minimal parabolic with a partner over H suffices to test
relative complete reducibility, even for disconnected reductive groups. -/
theorem isRelativelyGCompletelyReducible_iff_exists_minimal_partner
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∃ P, IsMinimalRelativeOvergroup k A K H P ∧
        ∃ Q, IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q := by
  have := finiteType_of_isReductive hG
  have := Algebra.FiniteType.isNoetherianRing k A
  constructor
  · intro h
    obtain ⟨P, hm, -⟩ := (top_isRelativeRParabolic (R := k) (A := A) (K := K)).exists_minimal_overgroup
      (show H ≤ ⊤ from le_top)
    exact ⟨P, hm, isRelativelyGCompletelyReducible_iff_exists_partner.mp h P hm.1.1 hm.1.2⟩
  · rintro ⟨P, hm, hs⟩
    exact hm.relativeCR_of_partner hG hs fun _ hq _ => hm.1.1.containsMaxTorusOf_inf hK hq

end AlgebraicGeometry.GroupScheme
