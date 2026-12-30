import Papers.OnRelativeCompleteReducibility.Opposition.Incidence.SimultaneousLevis
import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.ConjugateLevi
import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.TorusLevi

/-!
# Maximal tori in intersections over a relatively CR subgroup

Suppose H is relatively completely reducible. The allowed parabolics
through H are exactly the parabolics allowed by C_K(H). In any family
of them, the intersection contains a maximal torus of K° exactly when
it contains a maximal torus of C_K(H)°. Equivalently, it contains a
minimal allowed Levi over H. No reductivity of K is needed.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- The signed test at P is precisely membership in the
parabolic family defined by C_K(H). -/
theorem isRelativeRParabolic_centralizerOfPoints_iff [Infinite k] :
    IsRelativeRParabolic k A (K.centralizerOfPoints H) P ↔ HasRelativeLeviContaining k A K P H := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨⟨d, hd⟩, h⟩ := (K.exists_cocharacter_centralizerOfPoints_iff H _).mp ⟨c, rfl⟩
    exact ⟨d, by rw [hd], by rw [hd]; exact h⟩
  · rintro ⟨c, rfl, h⟩
    obtain ⟨d, hd⟩ := (K.exists_cocharacter_centralizerOfPoints_iff H _).mpr ⟨⟨c, rfl⟩, h⟩
    exact ⟨d, by rw [hd]⟩

/-- A family equality criterion over every infinite field. -/
theorem isRelativelyGCompletelyReducible_iff_parabolics_centralizerOfPoints [Infinite k] :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsRelativeRParabolic k A (K.centralizerOfPoints H) P ↔
        IsRelativeRParabolic k A K P ∧ H ≤ P := by
  simp only [isRelativeRParabolic_centralizerOfPoints_iff]
  constructor
  · intro h P
    refine ⟨fun hp => ⟨hp.isRelativeRParabolic, hp.le⟩, ?_⟩
    rintro ⟨⟨c, rfl⟩, hh⟩
    exact h c hh
  · intro h c hc
    exact (h _).mpr ⟨⟨c, rfl⟩, hc⟩

variable [IsAlgClosed k] [Algebra.FiniteType k A]
  {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}

/-- A whole family can be represented simultaneously. -/
theorem containsMaxTorusOf_sInf_iff_commuting (hD : ∀ P ∈ D, IsRelativeRParabolic k A K P) :
    ContainsMaxTorusOf k A K (sInf D) ↔
      ∃ c : D → Cocharacter k K.carrier,
        (∀ i, i.val = dynamicParabolic k A (K.cocharacter k (c i))) ∧
        ∀ i j, CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k (c i)))
          (K.cocharacter k (c j)) := by
  constructor
  · rintro ⟨I, hT, ht⟩
    have h (i : D) := (hD i.val i.property).exists_cocharacter_of_maxTorus_le hT
      (fun g hg => Subgroup.mem_sInf.mp (ht g hg) _ i.property)
    choose c hc hp using h
    have hI := hT.toIsTorusIdeal.comap_mk (K.identityComponentIdeal k A)
    exact ⟨c, hp, fun i j a ha => hc j a
      (dynamicLeviIdeal_le_of_cocharFactorsThrough hI (hc i) ha)⟩
  · rintro ⟨c, hp, hc⟩
    obtain ⟨e, -, he⟩ := exists_cocharacter_levi_iInf c hc
    refine (containsMaxTorusOf_dynamicLevi e).mono (le_sInf fun P hP => ?_)
    let i : D := ⟨P, hP⟩
    exact he.le.trans ((iInf_le _ i).trans
      ((dynamicLevi_le_dynamicParabolic _ _ _).trans (hp i).ge))

/-- A simultaneous conjugator places the common Levi above H and
inside all the prescribed parabolics. Minimise once more above H. -/
theorem IsRelativelyGCompletelyReducible.containsMaxTorusOf_sInf_iff_minimalLevi
    (hG : IsReductive k (Spec[k] A)) (h : IsRelativelyGCompletelyReducible k A K H)
    (hD : ∀ P ∈ D, IsRelativeRParabolic k A K P) (hh : H ≤ sInf D) :
    ContainsMaxTorusOf k A K (sInf D) ↔
      ∃ L, IsMinimalRelativeLevi k A K H L ∧ L ≤ sInf D := by
  constructor
  · intro ht
    obtain ⟨c, hp, hc⟩ := (containsMaxTorusOf_sInf_iff_commuting hD).mp ht
    have hh' (i : D) : H ≤ dynamicParabolic k A (K.cocharacter k (c i)) :=
      hh.trans ((sInf_le i.property).trans (hp i).le)
    obtain ⟨a, ha, hx⟩ := h.exists_conjugator_of_commuting hG c hc hh'
    obtain ⟨e, -, he⟩ := exists_cocharacter_levi_iInf c hc
    obtain ⟨f, hf⟩ := K.exists_conjugate_cocharacter e ha
    have hl : H ≤ dynamicLevi k A (K.cocharacter k f) := by
      intro x hx'
      rw [hf, mem_dynamicLevi_conj_iff, he]
      exact Subgroup.mem_iInf.mpr fun i => (hx i).2 x hx'
    have hs : dynamicLevi k A (K.cocharacter k f) ≤ sInf D := by
      refine le_sInf fun P hP => ?_
      let i : D := ⟨P, hP⟩
      intro x hx'
      rw [hf, mem_dynamicLevi_conj_iff, he] at hx'
      have hap : a ∈ P := (hp i).ge (hx i).1
      have hxp : a⁻¹ * x * a ∈ P := (hp i).ge
        (dynamicLevi_le_dynamicParabolic _ _ _ (Subgroup.mem_iInf.mp hx' i))
      have hax := mul_mem (mul_mem hap hxp) (inv_mem hap)
      rwa [mul_assoc a _ a⁻¹, mul_inv_cancel_right, mul_inv_cancel_left] at hax
    have := Algebra.FiniteType.isNoetherianRing k A
    have he' : IsRelativeRLevi k A K (dynamicLevi k A (K.cocharacter k f)) := ⟨f, rfl⟩
    obtain ⟨M, hm, hle⟩ := he'.exists_minimal hl
    exact ⟨M, hm, hle.trans hs⟩
  · rintro ⟨L, hm, hle⟩
    obtain ⟨c, rfl⟩ := hm.1.1
    exact (containsMaxTorusOf_dynamicLevi c).mono hle

/-- Passing to the centraliser preserves precisely which families
over H share a maximal torus. The two maximal tori may of course
have different dimensions. -/
theorem IsRelativelyGCompletelyReducible.containsMaxTorusOf_sInf_iff_centralizer
    (hG : IsReductive k (Spec[k] A)) (h : IsRelativelyGCompletelyReducible k A K H)
    (hD : ∀ P ∈ D, IsRelativeRParabolic k A K P) (hh : H ≤ sInf D) :
    ContainsMaxTorusOf k A K (sInf D) ↔ ContainsMaxTorusOf k A (K.centralizerOfPoints H) (sInf D) := by
  have hC (P) (hp : P ∈ D) : IsRelativeRParabolic k A (K.centralizerOfPoints H) P :=
    ((isRelativelyGCompletelyReducible_iff_parabolics_centralizerOfPoints.mp h) P).mpr
      ⟨hD P hp, hh.trans (sInf_le hp)⟩
  rw [containsMaxTorusOf_sInf_iff_exists_levi hC]
  constructor
  · intro ht
    obtain ⟨L, hm, hl⟩ := (h.containsMaxTorusOf_sInf_iff_minimalLevi hG hD hh).mp ht
    obtain ⟨d, hd⟩ := isRelativeRLevi_centralizerOfPoints_iff.mpr hm.1
    exact ⟨d, hd.ge.trans hl⟩
  · rintro ⟨d, hd⟩
    have hl : IsRelativeRLevi k A (K.centralizerOfPoints H)
        (dynamicLevi k A ((K.centralizerOfPoints H).cocharacter k d)) := ⟨d, rfl⟩
    obtain ⟨c, he⟩ := (isRelativeRLevi_centralizerOfPoints_iff.mp hl).1
    exact (containsMaxTorusOf_dynamicLevi c).mono (he.ge.trans hd)

/-- A test by arbitrary families of allowed parabolics. The forward
implication does all the work. Singletons suffice for the converse. -/
theorem isRelativelyGCompletelyReducible_iff_families_minimalLevi
    (hG : IsReductive k (Spec[k] A)) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ D : Set (Subgroup (Points (Spec[k] A) (baseSpec k))),
        (∀ P ∈ D, IsRelativeRParabolic k A K P) → H ≤ sInf D →
        ContainsMaxTorusOf k A K (sInf D) →
        ∃ L, IsMinimalRelativeLevi k A K H L ∧ L ≤ sInf D := by
  refine ⟨fun h _ hD hh => (h.containsMaxTorusOf_sInf_iff_minimalLevi hG hD hh).mp, ?_⟩
  intro h c hc
  let S := dynamicParabolic k A (K.cocharacter k c)
  have hs : IsRelativeRParabolic k A K S := ⟨c, rfl⟩
  have ht : ContainsMaxTorusOf k A K S :=
    (containsMaxTorusOf_dynamicLevi c).mono (dynamicLevi_le_dynamicParabolic _ _ _)
  have hm := h {S} (by simpa only [Set.mem_singleton_iff, forall_eq] using hs)
  rw [sInf_singleton] at hm
  obtain ⟨L, hl, hp⟩ := hm hc ht
  obtain ⟨d, rfl⟩ := hl.1.1
  have hcr := (containsMaxTorusOf_dynamicLevi d).relativeCR_of_isRLevi hG
    ⟨K.cocharacter k d, rfl⟩
  obtain ⟨e, he, hh⟩ := hcr c hp
  exact ⟨e, he, hl.1.2.trans hh⟩

end AlgebraicGeometry.GroupScheme
