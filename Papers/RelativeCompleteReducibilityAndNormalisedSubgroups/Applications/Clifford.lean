import CompleteReducibility.NormaliserInterval
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.Reductivity

/-! # Normal subgroups and normalisers

Gruchot, Litterick and Röhrle, Theorem 4.8. All subgroup operations on
H are internal to N. The quotient comparison uses the geometric points
of the reduced normaliser, so no reductivity of N is required. -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
local notation:max "Nrm" H:max => normalizer (SetLike.coe (H : Subgroup _))
local notation:max "Cent" H:max => centralizer (SetLike.coe (H : Subgroup _))

private theorem normal_image {G D : Type u} [Group G] [Group D] (p : G →* D)
    (X Y : Subgroup G) (h : Y ≤ Nrm X) : Y.map p ≤ Nrm (X.map p) :=
  (Subgroup.map_mono h).trans (Subgroup.le_normalizer_map p)

/-- Under a quotient map N → Q the normaliser of HC maps onto the
normaliser of the image of H. Here HC is the full preimage of that image,
as needed for the upper bound in Theorem 4.8(2). -/
private theorem quotient_normaliser {G D : Type u} [Group G] [Group D] (p : G →* D)
    (hp : Function.Surjective p) (H : Subgroup G) :
    (Nrm (H ⊔ p.ker)).map p = Nrm (H.map p) := by
  rw [← Subgroup.comap_map_eq,← Subgroup.comap_normalizer_eq_of_surjective _ hp,
    Subgroup.map_comap_eq_self_of_surjective hp]

variable (π : B →ₐc[k] A) (hQ : IsReductive k (Spec[k] B))
local notation "CR" H:max => IsGCompletelyReducible k B
  (Subgroup.map (MulEquiv.toMonoidHom (ev B)) (Subgroup.map (pull π) H))

include hQ

omit [Algebra.FiniteType k A] in
private theorem normal_down {H D : Subgroup (Pt A)} (hd : D ≤ H)
    (hn : H ≤ Nrm D) (hc : CR H) : CR D := by
  refine isGCompletelyReducible_of_normalises hQ (Subgroup.map_mono hd) ?_ hc
  exact fun _ hy x hx => (mem_normalizer_iff.mp (normal_image (pull π) D H hn hy) x).mp hx

private theorem normal_interval (hs : Function.Surjective (pull π))
    (H D : Subgroup (Pt A)) (hd : IsZariskiClosedPoints D)
    (hl : H ⊔ (pull π).ker ⊔ V (closureIdentityIdeal (Nrm (H ⊔ (pull π).ker))) ≤ D ⊔ (pull π).ker)
    (hu : D ⊔ (pull π).ker ≤ Nrm (H ⊔ (pull π).ker)) (hc : CR H) : CR D := by
  have he := quotient_normaliser (pull π) hs H
  refine isGCompletelyReducible_of_normaliser_interval hQ hc (hd.map_morphism π) ?_ ?_ ?_
  · rw [map_le_iff_le_comap,comap_map_eq]
    exact le_trans le_sup_left (le_trans le_sup_left hl)
  · intro x hx
    rw [← he] at hx
    obtain ⟨y,hy,rfl⟩ := exists_mem_killSubgroup_closureIdentityIdeal_map π _ hx
    change y ∈ (D.map (pull π)).comap (pull π)
    rw [comap_map_eq]
    exact ((le_trans le_sup_right hl) : V (closureIdentityIdeal (Nrm (H ⊔ (pull π).ker))) ≤ _) hy
  · rw [← he]
    exact Subgroup.map_mono (le_trans le_sup_left hu)

omit hQ

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Npts" => WithConv ((A ⧸ Rₙ) →ₐ[k] k)
local notation "Cₙ" => Subgroup.comap (inc Rₙ) (centraliserPoints k I₀)
local notation "Rel" H:max => IsRelativelyGCompletelyReducible k A Kₛ
  (Subgroup.map (MulEquiv.toMonoidHom (ev A)) (Subgroup.map (inc Rₙ) H))
include hG hK

set_option maxHeartbeats 800000 in
/-- Journal Theorem 4.8, parts (1)–(4). The product HC is written as
a join since C is normal in N. Part (2) uses the identity component of
the normaliser of this product. -/
theorem theorem_4_8 (H : Subgroup Npts) :
    (∀ D : Subgroup Npts, D ≤ H → H ≤ Nrm D → Rel H → Rel D) ∧
    (∀ D : Subgroup Npts, IsZariskiClosedPoints D →
      H ⊔ Cₙ ⊔ V (closureIdentityIdeal (Nrm (H ⊔ Cₙ))) ≤ D ⊔ Cₙ →
      D ⊔ Cₙ ≤ Nrm (H ⊔ Cₙ) → Rel H → Rel D) ∧
    (Rel H ↔ Rel (Nrm (H ⊔ Cₙ))) ∧
    (Rel H → Rel (Cent (H ⊔ Cₙ))) := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  obtain ⟨Q,_,_,_,_,p,hs,hk⟩ := normaliser_quotient (k := k) I₀
  obtain ⟨hr,ht⟩ := comparison_points hG K hK p hs hk
  have he : (Nrm (H ⊔ Cₙ)).map (pull p) = Nrm (H.map (pull p)) := by
    rw [← hk]
    exact quotient_normaliser (pull p) hs H
  have iffN : Rel H ↔ Rel (Nrm (H ⊔ Cₙ)) := by
    rw [ht,ht,he]
    refine ⟨isGCompletelyReducible_normaliser hr,?_⟩
    exact isGCompletelyReducible_of_normalises hr le_normalizer fun _ hn x hx =>
      (mem_normalizer_iff.mp hn x).mp hx
  refine ⟨?_,?_,iffN,?_⟩
  · intro D hd hn hc
    exact (ht D).mpr (normal_down p hr hd hn ((ht H).mp hc))
  · intro D hd hl hu hc
    rw [← hk] at hl hu
    exact (ht D).mpr (normal_interval p hr hs H D hd hl hu ((ht H).mp hc))
  · intro hc
    have hnorm : Nrm (H ⊔ Cₙ) ≤ Nrm (Cent (H ⊔ Cₙ)) := by
      have h := normal_subgroupOf_centralizer_normalizer (↑(H ⊔ Cₙ : Subgroup Npts) : Set Npts)
      exact (Subgroup.normal_subgroupOf_iff_le_normalizer (centralizer_le_normalizer _)).mp h
    exact (ht _).mpr (normal_down p hr (centralizer_le_normalizer _) hnorm
      ((ht _).mp (iffN.mp hc)))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
