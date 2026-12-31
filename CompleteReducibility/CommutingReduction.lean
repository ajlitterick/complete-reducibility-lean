import CompleteReducibility.CharZeroCR
import CompleteReducibility.ClassicalCommutingCR
import CompleteReducibility.SimpleFactorCR

/-! # Reduction of the absolute commuting product theorem to exceptional factors

The absolute commuting product theorem on geometric points and its
transport through the derived subgroup.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.CommutingConnectedProductGCR

variable {k A : Type u} [Field k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Apply the absolute statement to connected closed subgroups given by their points. -/
theorem apply_points (h : CommutingConnectedProductGCR k A)
    {X Y : Subgroup (Pt A)} (hx : IsConnectedClosedPoints X)
    (hy : IsConnectedClosedPoints Y) (hc : ∀ x ∈ X, ∀ y ∈ Y, Commute x y)
    (hX : IsGCompletelyReducible k A (X.map (ev A).toMonoidHom))
    (hY : IsGCompletelyReducible k A (Y.map (ev A).toMonoidHom)) :
    IsGCompletelyReducible k A ((X ⊔ Y).map (ev A).toMonoidHom) := by
  have := hx.2
  have := hy.2
  have h' := h (vanishingIdeal k A X) (vanishingIdeal k A Y)
  rw [killSubgroup_vanishingIdeal_eq hx.1,killSubgroup_vanishingIdeal_eq hy.1] at h'
  exact h' hc hX hY

/-- In characteristic zero the product is completely reducible because the
two connected subgroups, and hence their commuting product, are reductive. -/
theorem of_charZero [CharZero k] [IsDomain A] (hr : IsReductive k (Spec[k] A)) :
    CommutingConnectedProductGCR k A := by
  intro I J _ _ _ _ hc hI hJ
  have : IsDomain (A ⧸ I) := Ideal.Quotient.isDomain I
  have : IsDomain (A ⧸ J) := Ideal.Quotient.isDomain J
  have rI := (isReductive_quotient_of_eq _ I (closureIdentityIdeal_killSubgroup I)
    ⟨isDomain_closureIdentityIdeal _, identityComponentReductiveOfGCR hr I hI⟩).2
  have rJ := (isReductive_quotient_of_eq _ J (closureIdentityIdeal_killSubgroup J)
    ⟨isDomain_closureIdentityIdeal _, identityComponentReductiveOfGCR hr J hJ⟩).2
  obtain ⟨hd,hcl⟩ := isDomain_vanishingIdeal_sup (k := k) I J
  have hred := isReductive_vanishingIdeal_sup_of_commute I J rI rJ hc
  have := isReduced_of_isReductive hr
  have h := isGCompletelyReducible_of_charZero hred
    (mkH (vanishingIdeal k A (V I ⊔ V J)))
  rwa [MonoidHom.range_eq_map, map_top_pull_mk_eq_killSubgroup,
    killSubgroup_vanishingIdeal_eq hcl] at h

/-- Pass to the derived subgroup of a connected reductive group. -/
theorem of_derived [IsDomain A] (hr : IsReductive k (Spec[k] A))
    (h : CommutingConnectedProductGCR k A) :
    CommutingConnectedProductGCR k (A ⧸ derivedIdeal k A) := by
  have : IsDomain (A ⧸ derivedIdeal k A) := isDomain_quotient_derivedIdeal
  refine commutingConnectedProductGCR_of_isGHereditary h _
    (isGHereditary_of_normal hr _ ?_ (isReductive_derivedSubgroup hr))
  intro g x hx
  rw [mem_killSubgroup_iff,killsIdeal_derivedIdeal_iff] at hx ⊢
  exact (normal_derivedPoints (k := k) (A := A)).conj_mem x hx g

/-- Identify the connected group with the model of its identity component. -/
theorem of_component [IsDomain A] (hr : IsReductive k (Spec[k] A))
    (h : CommutingConnectedProductGCR k (A ⧸ identityComponentIdeal k A)) :
    CommutingConnectedProductGCR k A := by
  let I := identityComponentIdeal k A
  have hI : I ≤ ⊥ := ((connectedSpace_spec_iff_identityComponentIdeal_eq_bot k A).mp
    ((connectedSpace_spec_iff_isDomain k A).mpr inferInstance)).le
  have hi : Function.Injective (mkH I) := by
    rw [injective_iff_map_eq_zero]
    exact fun _ hx => hI (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  refine commutingConnectedProductGCR_of_isogeny' (mkH I) hi
    ((Set.finite_singleton 1).subset ?_) hr (isReductive_quotient_identityComponentIdeal hr) h
  intro x hx
  exact kPointsPullHom_mk_injective I ((MonoidHom.mem_ker.mp hx).trans (map_one _).symm)

variable [IsDomain A] (hr : IsReductive k (Spec[k] A)) (T : Ideal A)
  [T.IsHopfIdeal k] [IsDomain (A ⧸ T)] (hT : IsMaxTorusIdeal k A T)

/-- Reduction of Bate–Martin–Röhrle, Theorem 1.3, to just those exceptional
simple factors actually present in the ambient group. -/
theorem of_exceptional (b : (reductiveRootDatum T hr hT).Base)
    (hp : 3 < ringChar k ∨ IsGoodCharGroup T hr hT (ringChar k))
    (hex : ∀ C, (simpleFactorType T hr hT b C).isExceptional →
      (3 < ringChar k ∨ (simpleFactorType T hr hT b C).IsGoodChar (ringChar k)) →
      CommutingConnectedProductGCR k (A ⧸ simpleFactorIdeal T hr hT C)) :
    CommutingConnectedProductGCR k A := by
  refine commutingConnectedProductGCR_of_simpleFactors T hr hT fun C => ?_
  let t := simpleFactorType T hr hT b C
  have hgood : t.IsGoodChar (ringChar k) ∨ 3 < ringChar k := by
    rcases hp with hp | hp
    · exact Or.inr hp
    left
    rcases CharP.char_is_prime_or_zero k (ringChar k) with hpr | h0
    · have := finite_rootSet_subtype T hT
      have := isReduced_reductiveRootDatum T hr hT
      obtain ⟨i,rfl⟩ := rootComp_surjective C
      exact fun hbad => hp ⟨hpr,b,_,(comp_isBadPrime_iff b (compOfRoot b i) hpr).mpr hbad⟩
    · rw [h0]
      exact t.isGoodChar_zero
  by_cases hc : t.IsClassical
  · exact classicalFactorCommutingGCR k A hr T hT b C hc hgood
  · apply hex C _ hgood.symm
    change t.isExceptional
    have step (u : SimpleDynkinType) (hu : ¬ u.IsClassical) : u.isExceptional := by
      cases u <;> first | trivial | exact False.elim (hu trivial)
    exact step t hc

end AlgebraicGeometry.GroupScheme.CommutingConnectedProductGCR
