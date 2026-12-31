import AlgGroups.Structure.Rationality.DerivedStability
import AlgGroups.Structure.Subgroups.NormaliserComponent
import CompleteReducibility.Relative.Morphisms.RationalComparison
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.ClosedOrbits.Actors
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Supplement

/-! # Rational models of the normaliser and its quotient

We use ground coordinates on N and Q = N/C. A closed immersion
of N and the quotient map identify their geometric points, respectively,
with the normaliser of K° and its quotient by the centraliser.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k : Type u} [Field k] [IsAlgClosed k]
local notation:max "Pt" Y:max => WithConv (Y →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" g:max => kPointsPullHom (k := k) g
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "inc" I:max => pull (mkH I)

section Transfer

variable {A D : Type u} [CommRing A] [HopfAlgebra k A] [CommRing D] [HopfAlgebra k D]
  [Algebra.FiniteType k D] [_root_.IsReduced D]

/-- Identify the given immersion with the canonical presentation by
the vanishing ideal of its image. -/
private theorem model_equiv {j : A →ₐc[k] D} (hj : Function.Surjective j)
    {N : Subgroup (Pt A)} (hN : (pull j).range = N) :
    let L := vanishingIdeal k A N
    ∃ r : D →ₐc[k] (A ⧸ L), r.comp j = mkH L ∧ Function.Surjective (pull r) := by
  intro L
  have hker (a : A) : j a = 0 ↔ a ∈ L := by
    constructor
    · intro ha x hx
      obtain ⟨y,rfl⟩ := hN.ge hx
      change y.ofConv (j a) = 0
      rw [ha, map_zero]
    · intro ha
      exact eq_zero_of_forall_ofConv (k := k) fun y => ha _ (hN.le ⟨y,rfl⟩)
  let e := quotBialgEquivOfSurjective L j hj hker
  let r := e.symm.toBialgHom
  have hr : r.comp j = mkH L := BialgHom.ext fun a =>
    e.symm_apply_apply (Ideal.Quotient.mk L a)
  refine ⟨r,hr,fun x => ⟨pull e.toBialgHom x,?_⟩⟩
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro d
  exact congrArg x.ofConv (e.apply_symm_apply d)

end Transfer

variable {F A B D : Type u} [Field F] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [Algebra.FiniteType F A]
  [CommRing B] [HopfAlgebra F B] [Algebra.FiniteType F B]
  [CommRing D] [HopfAlgebra F D] [Algebra.FiniteType F D]
local notation:max "Geo" Y:max => (k ⊗[F] Y)

variable (F) in
/-- Data in Theorem 7.4. The source and target of π are supplied
by their F-models D and B. Reducedness of the scheme kernel of π
expresses that the quotient is by the reduced centraliser. -/
structure GroundNormaliser (K : Ideal (Geo A)) [K.IsHopfIdeal k]
    (j : Geo A →ₐc[k] Geo D) (π : Geo B →ₐc[k] Geo D) : Prop where
  ambient : IsReductive k (Spec[k] (Geo A))
  actor : IsReductive k (Spec[k] (Geo A ⧸ K))
  defined : IsDefinedOver (k := k) (A₀ := A) F
    ((ClosedSubgroupScheme.ofHopfIdeal k (Geo A) K).pointsSubgroup (baseSpec k))
  immersion : GroundImmersion F j
  image : (pull j).range = normaliserPoints k
    ((identityComponentIdeal k (Geo A ⧸ K)).comap (Ideal.Quotient.mk K))
  quotient : DefinedMap F π
  onto : Function.Surjective (pull π)
  kernel : (pull π).ker = (centraliserPoints k
    ((identityComponentIdeal k (Geo A ⧸ K)).comap (Ideal.Quotient.mk K))).comap (pull j)

variable {K : Ideal (k ⊗[F] A)} [K.IsHopfIdeal k] {j : (k ⊗[F] A) →ₐc[k] (k ⊗[F] D)}
  {π : (k ⊗[F] B) →ₐc[k] (k ⊗[F] D)}
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (Geo A ⧸ K))
local notation "Rₙ" => vanishingIdeal k (Geo A) (normaliserPoints k I₀)
local notation "Xₙ" => Subgroup.comap (pull j) (V K)

namespace GroundNormaliser

variable (h : GroundNormaliser F K j π)
include h

omit [Algebra.FiniteType F B] [Algebra.FiniteType F D] in
theorem actor_le : V K ≤ (pull j).range := by
  have := isReduced_of_isReductive h.actor
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K
    (identityComponentIdeal k (Geo A ⧸ K))
  have : IsDomain (Geo A ⧸ I₀) := isDomain_of_bialgEquiv e
  rw [h.image,← (reduced_normaliser I₀).2,← inc_range Rₙ]
  exact (actor_in_normaliser K h.actor).ge.trans (map_le_range _ _)

omit [Algebra.FiniteType F B] [Algebra.FiniteType F D] in
theorem component_central [Ideal.IsHopfIdeal k I₀]
    (x : Pt (Geo D)) (hx : x ∈ (pull π).ker) (y : Pt (Geo D))
    (hy : pull j y ∈ V I₀) : Commute x y := by
  have := isReduced_of_isReductive h.actor
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K
    (identityComponentIdeal k (Geo A ⧸ K))
  have : IsDomain (Geo A ⧸ I₀) := isDomain_of_bialgEquiv e
  apply injective_kPointsPullHom_of_surjective h.immersion.surj
  rw [map_mul,map_mul]
  exact ((central_iff I₀ _).mp (mem_comap.mp (h.kernel.le hx)) _ hy).eq

variable [_root_.IsReduced (k ⊗[F] D)] [_root_.IsReduced (k ⊗[F] B)]

set_option maxHeartbeats 700000 in
theorem supplement :
    IsReductive k (Spec[k] (Geo B)) ∧
    ∃ (J : Ideal (Geo A)) (_ : J.IsHopfIdeal k) (m : Geo D →ₐc[k] (Geo A ⧸ J)),
      StableSupplement F m π ∧
      (V (identityComponentIdeal k (Geo A ⧸ J))).map (pull m) ≤ Xₙ := by
  let I := I₀
  let L := Rₙ
  have := isReduced_of_isReductive h.actor
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K
    (identityComponentIdeal k (Geo A ⧸ K))
  have : IsDomain (Geo A ⧸ I) := isDomain_of_bialgEquiv e
  obtain ⟨r,hr,hr'⟩ := model_equiv h.immersion.surj h.image
  have hpt (x : Pt (Geo A ⧸ L)) : pull j (pull r x) = inc L x := by
    change ((pull j).comp (pull r)) x = _
    rw [← kPointsPullHom_comp,hr]
  obtain ⟨J,_,_,hM,_,hd,_,_,⟨m₀,he,hres⟩,_⟩ := lemma_3_1 h.ambient K h.actor
  have hsur : Function.Surjective (pull (r.comp π)) := by
    rw [kPointsPullHom_comp]
    exact h.onto.comp hr'
  have hker : (pull (r.comp π)).ker = (centraliserPoints k I).comap (inc L) := by
    ext x
    rw [kPointsPullHom_comp,MonoidHom.mem_ker,MonoidHom.comp_apply,← MonoidHom.mem_ker,
      h.kernel,mem_comap,hpt,mem_comap]
  obtain ⟨hQ,hs,hf⟩ := hres (Geo B) (r.comp π) hsur hker
  let m := m₀.comp r
  have he' : m.comp j = mkH J := by
    change m₀.comp (r.comp j) = _
    rw [hr,he]
  let Y := (V (identityComponentIdeal k (Geo A ⧸ J))).map (pull m)
  have hY : Y.map (pull j) = ⁅V I,V I⁆ := by
    unfold Y
    rw [Subgroup.map_map,← kPointsPullHom_comp,he',hd,comap_points K]
  have hY' : Y = (⁅V I,V I⁆ : Subgroup (Pt (Geo A))).comap (pull j) := by
    rw [← hY,Subgroup.comap_map_eq_self_of_injective
      (injective_kPointsPullHom_of_surjective h.immersion.surj)]
  have hy (x : Pt (Geo D)) (hx : x ∈ Y) : pull j x ∈ V I :=
    commutator_le_self _ (hY.le ⟨x,hx,rfl⟩)
  refine ⟨hQ,J,‹J.IsHopfIdeal k›,m,⟨hM,hs,hf,?_,?_⟩,?_⟩
  · intro γ x hx
    have ht : pull j (twist γ x) = twist γ (pull j x) := h.immersion.defined.transport γ.toAlgHom x
    apply hY'.ge
    rw [mem_comap,ht]
    exact twist_derived K h.defined γ _ (hY.le ⟨x,hx,rfl⟩)
  · exact fun x hx y hy' => h.component_central x hx y (hy y hy')
  · intro x hx
    have hz := hy x hx
    rw [comap_points K] at hz
    exact (inc_range K).le (map_le_range _ _ hz)

end GroundNormaliser

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
