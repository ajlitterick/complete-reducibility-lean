import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.TorusRepresentatives
import Papers.OnRelativeCompleteReducibility.Opposition.Meets

/-!
# Which Levis can be realised by cocharacters of K?

Let P be allowed, L an ambient Levi of P. In a reductive ambient
group, the image of an allowed cocharacter can define (P,L) exactly
when L contains a maximal torus of the reduced identity component of K.
Equivalently L is relatively completely reducible. Applied to a common
Levi this gives a criterion for a prescribed pair, for arbitrary K.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] {K : ClosedSubgroupScheme (Spec[k] A)}
  {H L P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

section

variable (k A K)

/-- H contains the k-points of a maximal torus of the reduced
identity component of K, using its preimage ideal in A. -/
def ContainsMaxTorusOf (H : Subgroup (Points (Spec[k] A) (baseSpec k))) : Prop :=
  ∃ I : Ideal (A ⧸ K.identityComponentIdeal k A), IsMaxTorusIdeal k _ I ∧
    ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A
      (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A))) g → Spec.mapMulEquiv g ∈ H

end

theorem ContainsMaxTorusOf.mono (ht : ContainsMaxTorusOf k A K H) (h : H ≤ L) :
    ContainsMaxTorusOf k A K L := by
  obtain ⟨I, hT, hi⟩ := ht
  exact ⟨I, hT, fun g hg => h (hi g hg)⟩

/-- A cocharacter in a connected reduced subgroup lies in a maximal
torus there, whose preimage ideal contains the ambient Levi ideal. -/
theorem exists_isMaxTorusIdeal_of_cocharFactorsThrough (J : Ideal A)
    [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (c : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough J c) :
    ∃ I : Ideal (A ⧸ J), IsMaxTorusIdeal k _ I ∧
      dynamicLeviIdeal k A c ≤ I.comap (Ideal.Quotient.mk J) := by
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  obtain ⟨I, hT, hi⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le
    (k := k) (A := A ⧸ J) (cocharRestrict J c hc)
  refine ⟨I, hT, Ideal.map_le_iff_le_comap.mp ?_⟩
  rw [map_mk_dynamicLeviIdeal J c hc]
  exact hi

/-- Every allowed Levi contains a maximal torus of K°. -/
theorem containsMaxTorusOf_dynamicLevi (c : Cocharacter k K.carrier) :
    ContainsMaxTorusOf k A K (dynamicLevi k A (K.cocharacter k c)) := by
  obtain ⟨I, hT, he⟩ := exists_isMaxTorusIdeal_of_cocharFactorsThrough
    (K.identityComponentIdeal k A) _ (cocharFactorsThrough_identityComponentIdeal K c)
  exact ⟨I, hT, fun g hg => (killsIdeal_levi_iff_mem _ g).mp (fun a ha => hg a (he ha))⟩

theorem IsRelativeParabolicPartner.containsMaxTorusOf
    (h : IsRelativeParabolicPartner k A K P Q) : ContainsMaxTorusOf k A K (P ⊓ Q) := by
  obtain ⟨c, rfl, rfl⟩ := h
  rw [dynamicParabolic_inter_neg]
  exact containsMaxTorusOf_dynamicLevi c

/-- A reductive subgroup containing a maximal torus of K° is relatively CR.
Neither the ambient group nor the acting subgroup needs to be reductive. -/
theorem ContainsMaxTorusOf.relativeCR_of_reductive
    {M : ClosedSubgroupScheme (Spec[k] A)}
    (ht : ContainsMaxTorusOf k A K (M.pointsSubgroup (baseSpec k)))
    (hM : M.IsReductive k) :
    IsRelativelyGCompletelyReducible k A K (M.pointsSubgroup (baseSpec k)) := by
  obtain ⟨I, hT, hi⟩ := ht
  intro c hp
  have hP : IsRelativeRParabolic k A K (dynamicParabolic k A (K.cocharacter k c)) := ⟨c, rfl⟩
  obtain ⟨d, hd, he⟩ := hP.exists_cocharacter_of_maxTorus_le hT (fun g hg => hp (hi g hg))
  exact ⟨d, he, le_dynamicLevi_of_reductive_of_cocharEval_mem hM _
    (fun t => hi _ ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hd t)) (hp.trans he.le)⟩

theorem ContainsMaxTorusOf.relativeCR_of_isRLevi (ht : ContainsMaxTorusOf k A K L)
    (hG : IsReductive k (Spec[k] A)) (hl : IsRLevi k A L) :
    IsRelativelyGCompletelyReducible k A K L := by
  obtain ⟨M, hM, rfl⟩ := hl.exists_reductive_points hG
  exact ht.relativeCR_of_reductive hM

omit [Algebra.FiniteType k A] in
/-- An ambient Levi of an allowed P can be realised from K if and only
if the Levi is itself relatively CR. -/
theorem IsRLeviOf.relativeCR_iff_exists_cocharacter (hG : IsReductive k (Spec[k] A))
    (hl : IsRLeviOf k A L P) (hp : IsRelativeRParabolic k A K P) :
    IsRelativelyGCompletelyReducible k A K L ↔
      ∃ c : Cocharacter k K.carrier, P = dynamicParabolic k A (K.cocharacter k c) ∧
        L = dynamicLevi k A (K.cocharacter k c) := by
  have := finiteType_of_isReductive hG
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := hp
    have hle : L ≤ dynamicParabolic k A (K.cocharacter k d) := by
      obtain ⟨a, he, ha⟩ := hl
      rw [he, ha]
      exact dynamicLevi_le_dynamicParabolic _ _ _
    obtain ⟨c, he, hc⟩ := h d hle
    rw [he] at hl
    exact ⟨c, he, hl.eq_dynamicLevi_of_le hG hc⟩
  · rintro ⟨c, -, rfl⟩
    exact isRelativelyGCompletelyReducible_dynamicLevi_of_reductive c
      (isReductive_dynamicLevi_of_isReductive hG _)

/-- The obstruction to realising a Levi is precisely the failure to
contain a maximal torus of K°. -/
theorem IsRLeviOf.containsMaxTorusOf_iff (hG : IsReductive k (Spec[k] A))
    (hl : IsRLeviOf k A L P) (hp : IsRelativeRParabolic k A K P) :
    ContainsMaxTorusOf k A K L ↔
      ∃ c : Cocharacter k K.carrier, P = dynamicParabolic k A (K.cocharacter k c) ∧
        L = dynamicLevi k A (K.cocharacter k c) := by
  constructor
  · intro ht
    apply (hl.relativeCR_iff_exists_cocharacter hG hp).mp
    obtain ⟨a, -, ha⟩ := hl
    exact ht.relativeCR_of_isRLevi hG ⟨a, ha⟩
  · rintro ⟨c, -, rfl⟩
    exact containsMaxTorusOf_dynamicLevi c

/-- Q can be an arbitrary point subgroup. The conditions on the right
force it to be an allowed parabolic. -/
theorem isRelativeParabolicPartner_iff_common_levi_and_maxTorus
    (hG : IsReductive k (Spec[k] A)) (hp : IsRelativeRParabolic k A K P) :
    IsRelativeParabolicPartner k A K P Q ↔ IsRLeviOf k A (P ⊓ Q) P ∧
      IsRLeviOf k A (P ⊓ Q) Q ∧ ContainsMaxTorusOf k A K (P ⊓ Q) := by
  refine ⟨fun h => ⟨h.isRLeviOf_left, h.isRLeviOf_right, h.containsMaxTorusOf⟩, ?_⟩
  rintro ⟨hl, hr, ht⟩
  obtain ⟨c, rfl, hi⟩ := (hl.containsMaxTorusOf_iff hG hp).mp ht
  rw [hi] at hr
  exact ⟨c, rfl, hr.eq_neg_of_inf_eq hG hi⟩

/-- The existential ambient R-Levi test with no reductivity assumption on K.
The intersection must also contain a maximal torus of K°. -/
theorem isRelativelyGCompletelyReducible_iff_levi_and_maxTorus
    (hG : IsReductive k (Spec[k] A)) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsRelativeRParabolic k A K P → H ≤ P → ∃ Q, IsRelativeRParabolic k A K Q ∧
        H ≤ Q ∧ IsRLevi k A (P ⊓ Q) ∧ ContainsMaxTorusOf k A K (P ⊓ Q) := by
  constructor
  · intro h P hp hle
    obtain ⟨Q, hq, he⟩ := isRelativelyGCompletelyReducible_iff_exists_partner.mp h _ hp hle
    exact ⟨Q, hq.right, he, hq.isRLevi, hq.containsMaxTorusOf⟩
  · intro h c hc
    obtain ⟨Q, -, hq, hl, ht⟩ := h _ ⟨c, rfl⟩ hc
    obtain ⟨d, hd, he⟩ := ht.relativeCR_of_isRLevi hG hl c inf_le_left
    exact ⟨d, hd, (le_inf hc hq).trans he⟩

end AlgebraicGeometry.GroupScheme
