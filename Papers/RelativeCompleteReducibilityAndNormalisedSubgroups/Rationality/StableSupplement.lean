import CompleteReducibility.Relative.Semisimplification.FiniteSupplement
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Rationality.ConnectedSupplement
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Rationality.Normaliser

/-! # A Galois-stable choice of the supplement in Lemma 3.1 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct Pointwise
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

section Geometry

variable {k A D : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing D] [HopfAlgebra k D]
  [Algebra.FiniteType k D] [_root_.IsReduced D]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (Bialgebra.Quotient.mkBialgHom (R := k) I)

theorem component_closed_image (j : A →ₐc[k] D) :
    (V (identityComponentIdeal k D)).map (pull j) =
      V (closureIdentityIdeal (pull j).range) := by
  let J := vanishingIdeal k A (pull j).range
  let P := identityComponentIdeal k (A ⧸ J)
  obtain ⟨q,hs,he⟩ := image_projection j
  have : (P.comap (Ideal.Quotient.mk J)).IsHopfIdeal k :=
    isHopfIdeal_closureIdentityIdeal (pull j).range
  change _ = V (P.comap (Ideal.Quotient.mk J))
  rw [comap_points J P,component_image_eq q hs,Subgroup.map_map,he]

variable (K J : Ideal A) [K.IsHopfIdeal k] [J.IsHopfIdeal k]
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation "N" => normaliserPoints k I₀
local notation "C" => centraliserPoints k I₀

/-- The reduced geometric subgroup in Lemma 3.1 (1). -/
structure GeometricSupplement : Prop where
  reductive : IsReductive k (Spec[k] (A ⧸ J))
  subgroup : V J ≤ N
  component : (V (identityComponentIdeal k (A ⧸ J))).map (inc J) =
    ⁅(V (identityComponentIdeal k (A ⧸ K))).map (inc K),
      (V (identityComponentIdeal k (A ⧸ K))).map (inc K)⁆
  intersection : Finite (V J ⊓ C : Subgroup (Pt A))
  product : (N : Set (Pt A)) = (V J : Set (Pt A)) * (C : Set (Pt A))

end Geometry

variable {F k A B D : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
  [Algebra.IsAlgebraic F k]
  [CommRing A] [HopfAlgebra F A] [Algebra.FiniteType F A]
  [CommRing B] [HopfAlgebra F B]
  [CommRing D] [HopfAlgebra F D] [Algebra.FiniteType F D] [_root_.IsReduced (k ⊗[F] D)]
  {K : Ideal (k ⊗[F] A)} [K.IsHopfIdeal k] {j : (k ⊗[F] A) →ₐc[k] (k ⊗[F] D)}
  {π : (k ⊗[F] B) →ₐc[k] (k ⊗[F] D)}
local notation:max "Geo" Y:max => (k ⊗[F] Y)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (Geo A ⧸ K))

private theorem stable_sup {Γ G : Type u} [Group Γ] [Group G] {ρ : FiniteOrbitAction Γ G}
    {S T : Subgroup G} (hs : ρ.Stable S) (ht : ρ.Stable T) : ρ.Stable (S ⊔ T) := by
  intro γ x hx
  have h : (S ⊔ T).map (ρ.act γ) ≤ S ⊔ T := by
    rw [Subgroup.map_sup]
    exact sup_le_sup (map_le_iff_le_comap.mpr (fun _ hy => hs γ _ hy))
      (map_le_iff_le_comap.mpr (fun _ hy => ht γ _ hy))
  exact h ⟨x,hx,rfl⟩

theorem GroundNormaliser.stable_geometric (h : GroundNormaliser F K j π) :
    ∃ (J : Ideal (Geo A)) (_ : J.IsHopfIdeal k),
      GeometricSupplement (k := k) K J ∧ (twistAction F k A).Stable (V J) := by
  let I := I₀
  have := isReduced_of_isReductive h.actor
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K
    (identityComponentIdeal k (Geo A ⧸ K))
  have : IsDomain (Geo A ⧸ I) := isDomain_of_bialgEquiv e
  have hr : IsReductive k (Spec[k] (Geo A ⧸ I)) :=
    isReductive_of_bialgEquiv e (isReductive_quotient_identityComponentIdeal h.actor)
  obtain ⟨S,hS,hs,hcov⟩ := brion_stable (F := F) (k := k) D
  let T := S.map (pull j)
  let L := T ⊔ ⁅V I,V I⁆
  let J := vanishingIdeal k (Geo A) L
  have hT : Finite T := Set.finite_coe_iff.mpr ((Set.toFinite (S : Set (Pt (Geo D)))).image _)
  have htn : T ≤ normaliserPoints k I := (map_le_range _ _).trans h.image.le
  have hcomp := component_closed_image j
  rw [h.image] at hcomp
  obtain ⟨hm,hn,hd,hf,he⟩ := supplement_of_finite I hr T hT htn (fun x hx => by
    obtain ⟨g,rfl⟩ := h.image.ge hx
    obtain ⟨s,hs,hg⟩ := hcov g
    refine ⟨_,⟨s,hs,rfl⟩,hcomp.le ⟨_,inv_mem hg,?_⟩⟩
    rw [mul_inv_rev,inv_inv,map_mul,map_inv])
  have hl : (twistAction F k A).Stable L :=
    stable_sup (hs.map (fun γ => h.immersion.defined.transport γ.toAlgHom)) (twist_derived K h.defined)
  refine ⟨J,inferInstance,⟨hm,hn,?_,hf,he⟩,?_⟩
  · rw [← comap_points K]
    exact hd
  intro γ x hx
  apply (mem_killSubgroup_iff _ _).mpr
  intro a ha
  rw [twistAction_act,← WeightFiltration.semi_inv γ a,twist_semi,
    (mem_killSubgroup_iff J _).mp hx _ (stable_vanishing hl _ _ ha),map_zero]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
