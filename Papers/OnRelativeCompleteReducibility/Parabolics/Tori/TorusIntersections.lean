import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.Torus

/-!
# Common tori and intersections of allowed parabolics

An arbitrary intersection of allowed parabolics contains a maximal
torus of K° iff it contains L(c) for one cocharacter c of K. For two
members this is also equivalent to admitting commuting representatives.
No reductivity assumptions are made.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- A common torus gives a single cocharacter in that torus whose
Levi lies in the intersection, even for an infinite family. -/
theorem exists_levi_le_sInf_of_maxTorus_le
    {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}
    (hD : ∀ R ∈ D, IsRelativeRParabolic k A K R) {I : Ideal (A ⧸ K.identityComponentIdeal k A)}
    (hT : IsMaxTorusIdeal k _ I)
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A
      (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A))) g → Spec.mapMulEquiv g ∈ sInf D) :
    ∃ c : Cocharacter k K.carrier,
      CocharFactorsThrough (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A)))
        (K.cocharacter k c) ∧ dynamicLevi k A (K.cocharacter k c) ≤ sInf D := by
  have := Algebra.FiniteType.isNoetherianRing k A
  let J := I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A))
  have ht : IsTorusIdeal k A J := hT.toIsTorusIdeal.comap_mk (K.identityComponentIdeal k A)
  have := ht.isHopfIdeal
  refine sInf_induction_of_isRParabolic (fun R hR => (hD R hR).isRParabolic)
    (fun S => ∃ c : Cocharacter k K.carrier, CocharFactorsThrough J (K.cocharacter k c) ∧
      dynamicLevi k A (K.cocharacter k c) ≤ S) ?_ ?_
  · refine ⟨trivialCocharacter k K.carrier, ?_, le_top⟩
    rw [K.cocharacter_trivial]
    exact cocharFactorsThrough_trivialCocharacter J
  rintro R hR S - ⟨d, hd, hds⟩
  obtain ⟨c, hc, rfl⟩ := (hD R hR).exists_cocharacter_of_maxTorus_le hT
    (fun g hg => sInf_le hR (h g hg))
  have hcd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d) :=
    fun a ha => hd a (dynamicLeviIdeal_le_of_cocharFactorsThrough ht hc ha)
  obtain ⟨m, hm⟩ := exists_relative_cocharacter_nsmul_add c d hcd
  obtain ⟨e, he, -, hl⟩ := hm m le_rfl
  refine ⟨e, ?_, hl.le.trans (inf_le_inf (dynamicLevi_le_dynamicParabolic _ _ _) hds)⟩
  rw [cocharFactorsThrough_iff_forall_cocharEval] at hc hd ⊢
  intro t
  rw [he, ← mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal, map_mul, map_pow]
  exact mul_mem (pow_mem ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J _).mpr (hc t)) m)
    ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J _).mpr (hd t))

theorem containsMaxTorusOf_sInf_iff_exists_levi
    {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}
    (hD : ∀ R ∈ D, IsRelativeRParabolic k A K R) :
    ContainsMaxTorusOf k A K (sInf D) ↔
      ∃ c : Cocharacter k K.carrier, dynamicLevi k A (K.cocharacter k c) ≤ sInf D := by
  constructor
  · rintro ⟨I, hT, h⟩
    obtain ⟨c, -, hl⟩ := exists_levi_le_sInf_of_maxTorus_le hD hT h
    exact ⟨c, hl⟩
  · rintro ⟨c, hl⟩
    exact (containsMaxTorusOf_dynamicLevi c).mono hl

/-- All allowed parabolics through a specified maximal torus of K°
intersect in exactly one Levi, realised from that torus. -/
theorem exists_levi_eq_sInf_of_maxTorus
    {I : Ideal (A ⧸ K.identityComponentIdeal k A)} (hT : IsMaxTorusIdeal k _ I) :
    ∃ c : Cocharacter k K.carrier,
      CocharFactorsThrough (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A)))
        (K.cocharacter k c) ∧
      dynamicLevi k A (K.cocharacter k c) = sInf {R | IsRelativeRParabolic k A K R ∧
        ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A
          (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A))) g → Spec.mapMulEquiv g ∈ R} := by
  let J := I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A))
  let D := {R | IsRelativeRParabolic k A K R ∧
    ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A J g → Spec.mapMulEquiv g ∈ R}
  obtain ⟨c, hc, hl⟩ := exists_levi_le_sInf_of_maxTorus_le (D := D) (fun _ hR => hR.1) hT
    (fun g hg => Subgroup.mem_sInf.mpr fun _ hR => hR.2 g hg)
  refine ⟨c, hc, le_antisymm hl ?_⟩
  have ht : IsTorusIdeal k A J := hT.toIsTorusIdeal.comap_mk (K.identityComponentIdeal k A)
  have h (g : WithConv (A →ₐ[k] k)) (hg : KillsIdeal k A J g) :
      Spec.mapMulEquiv g ∈ dynamicLevi k A (K.cocharacter k c) :=
    (killsIdeal_levi_iff_mem _ _).mp fun a ha =>
      hg a (dynamicLeviIdeal_le_of_cocharFactorsThrough ht hc ha)
  have hp : IsRelativeParabolicPartner k A K (dynamicParabolic k A (K.cocharacter k c))
      (dynamicParabolic k A (K.cocharacter k c).neg) := ⟨c, rfl, rfl⟩
  rw [le_dynamicLevi_iff]
  exact ⟨sInf_le ⟨hp.left, fun g hg => ((le_dynamicLevi_iff _).mp le_rfl).1 (h g hg)⟩,
    sInf_le ⟨hp.right, fun g hg => ((le_dynamicLevi_iff _).mp le_rfl).2 (h g hg)⟩⟩

/-- For two allowed members a common maximal torus of K° is equivalent
to the possibility of choosing commuting representatives. -/
theorem IsRelativeRParabolic.containsMaxTorusOf_inf_iff_commuting
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    ContainsMaxTorusOf k A K (P ⊓ Q) ↔
      ∃ c d : Cocharacter k K.carrier, P = dynamicParabolic k A (K.cocharacter k c) ∧
        Q = dynamicParabolic k A (K.cocharacter k d) ∧
        CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d) := by
  constructor
  · rintro ⟨I, hT, h⟩
    obtain ⟨c, hc, hp⟩ := hP.exists_cocharacter_of_maxTorus_le hT (fun g hg => (h g hg).1)
    obtain ⟨d, hd, hq⟩ := hQ.exists_cocharacter_of_maxTorus_le hT (fun g hg => (h g hg).2)
    have ht := hT.toIsTorusIdeal.comap_mk (K.identityComponentIdeal k A)
    exact ⟨c, d, hp, hq, fun a ha => hd a (dynamicLeviIdeal_le_of_cocharFactorsThrough ht hc ha)⟩
  · rintro ⟨c, d, rfl, rfl, hcd⟩
    obtain ⟨m, hm⟩ := exists_relative_cocharacter_nsmul_add c d hcd
    obtain ⟨e, -, -, hl⟩ := hm m le_rfl
    exact (containsMaxTorusOf_dynamicLevi e).mono (hl.le.trans
      (inf_le_inf (dynamicLevi_le_dynamicParabolic _ _ _) (dynamicLevi_le_dynamicParabolic _ _ _)))

/-- For reductive K the common torus condition is automatic. -/
theorem IsRelativeRParabolic.containsMaxTorusOf_inf (hK : K.IsReductive k)
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    ContainsMaxTorusOf k A K (P ⊓ Q) := by
  obtain ⟨c, hp, hc⟩ := hP.exists_cocharacter_mem hQ hK
  obtain ⟨d, hq, hd⟩ := hQ.exists_cocharacter_in_levi_of_mem hc
  exact (hP.containsMaxTorusOf_inf_iff_commuting hQ).mpr ⟨c, d, hp, hq, hd⟩

end AlgebraicGeometry.GroupScheme
