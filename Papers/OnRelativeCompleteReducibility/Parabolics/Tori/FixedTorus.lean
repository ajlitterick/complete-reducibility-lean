import Papers.OnRelativeCompleteReducibility.Parabolics.Reconstruction
import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.TorusRepresentatives

/-!
# Finite reconstruction in a specified torus

For any reconstructed parabolic containing S, finite type suffices
to choose finitely many maximal representatives in S. Connected
reductive G guarantees reconstruction for all allowed parabolics,
giving both conclusions of Lemma 2.2(ii) for arbitrary closed K.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] {K : ClosedSubgroupScheme (Spec[k] A)}
  {P : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Reconstruction can be carried out with finitely many cocharacters
of K factoring through any specified maximal torus of K° contained in P.
This includes the empty intersection if P is the whole group. -/
theorem IsRelativeRParabolic'.exists_finset_of_maxTorus_le
    (hP : IsRelativeRParabolic' k A K P) {I : Ideal (A ⧸ K.identityComponentIdeal k A)}
    (hT : IsMaxTorusIdeal k _ I)
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A
      (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A))) g → Spec.mapMulEquiv g ∈ P) :
    ∃ s : Finset (Cocharacter k K.carrier),
      (∀ c ∈ s, CocharFactorsThrough (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A)))
        (K.cocharacter k c) ∧ IsMaximalRelativeRParabolic k A K
          (dynamicParabolic k A (K.cocharacter k c))) ∧
      P = s.inf (fun c => dynamicParabolic k A (K.cocharacter k c)) := by
  classical
  have := Algebra.FiniteType.isNoetherianRing k A
  let D := maximalRelativeOvergroups k A K P
  have he (j : D) := j.property.1.isRelativeRParabolic.exists_cocharacter_of_maxTorus_le hT
    fun g hg => j.property.2 (h g hg)
  choose c hc heq using he
  let F := fun j : D => dynamicParabolic k A (K.cocharacter k (c j))
  have hp : sInf D = ⨅ j, F j := by
    ext x
    rw [Subgroup.mem_sInf, Subgroup.mem_iInf]
    exact ⟨fun hx j => (heq j).le (hx _ j.property),
      fun hx Q hQ => (heq ⟨Q, hQ⟩).ge (hx ⟨Q, hQ⟩)⟩
  obtain ⟨t, ht⟩ := exists_finset_iInf_eq_of_killsIdeal F fun j =>
    ⟨dynamicParabolicIdeal k A (K.cocharacter k (c j)),
      fun g => (killsIdeal_parabolic_iff_mem _ g).symm⟩
  refine ⟨t.image c, ?_, ?_⟩
  · intro d hd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨hc j, (heq j) ▸ j.property.1⟩
  · rw [Finset.inf_image]
    exact hP.2.trans (hp.trans ht)

/-- Lemma 2.2(ii). Specifying that the unit values of c lie in S
suffices to obtain representatives factoring through S as morphisms. -/
theorem exists_finset_maximal_in_fixed_torus [ConnectedSpace (Spec ↧A)]
    (hG : IsReductive k (Spec[k] A)) (c : Cocharacter k K.carrier)
    {I : Ideal (A ⧸ K.identityComponentIdeal k A)} (hT : IsMaxTorusIdeal k _ I)
    (hc : ∀ t : kˣ, KillsIdeal k A (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A)))
      (cocharEval (k := k) (K.cocharacter k c) t)) :
    ∃ s : Finset (Cocharacter k K.carrier),
      (∀ d ∈ s, CocharFactorsThrough (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A)))
        (K.cocharacter k d) ∧ IsMaximalRelativeRParabolic k A K
          (dynamicParabolic k A (K.cocharacter k d))) ∧
      dynamicParabolic k A (K.cocharacter k c) =
        s.inf (fun d => dynamicParabolic k A (K.cocharacter k d)) := by
  have hm := (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr hc
  have hr : IsRelativeRParabolic k A K (dynamicParabolic k A (K.cocharacter k c)) := ⟨c, rfl⟩
  apply (hr.isRelativeRParabolic'_of_connected hG).exists_finset_of_maxTorus_le hT
  intro g hg
  have ht := hT.toIsTorusIdeal.comap_mk (K.identityComponentIdeal k A)
  exact (killsIdeal_parabolic_iff_mem _ _).mp fun a ha => hg a
    (dynamicLeviIdeal_le_of_cocharFactorsThrough ht hm
      (dynamicParabolicIdeal_le_dynamicLeviIdeal k A (K.cocharacter k c) ha))

end AlgebraicGeometry.GroupScheme
