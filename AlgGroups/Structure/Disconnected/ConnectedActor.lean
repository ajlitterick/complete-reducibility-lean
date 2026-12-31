import AlgGroups.Structure.Disconnected.CocharacterLifts
import AlgGroups.Structure.Dynamic.SubgroupCocharacters
import AlgGroups.Structure.Dynamic.Units.Centraliser
import AlgGroups.Structure.Kempf.RationalComodule
import AlgGroups.Structure.Morphisms.NormaliserPoints

/-! # The connected actor for rational destabilisation

Only cocharacters of K and their unipotent adjustments enter the
construction. Both lift to the connected component, even when K
itself is disconnected.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I

structure ConnectedActor (K : ClosedSubgroupScheme (Spec[k] A)) (f : A →ₐc[k] B) : Prop where
  surj : Function.Surjective f
  point : ∀ x, Spec.mapMulEquiv (pull f x) ∈ K.pointsSubgroup (baseSpec k)
  full : ∀ c : Cocharacter k (Spec[k] A), c.hom ∈ K.pointsSubgroup (Gm k) →
    ∃ d : Cocharacter k (Spec[k] B), cocharPush f d = c
  adjust : ∀ c : Cocharacter k (Spec[k] A), c.hom ∈ K.pointsSubgroup (Gm k) →
    ∀ x ∈ uniSubgroup k k c, Spec.mapMulEquiv x ∈ K.pointsSubgroup (baseSpec k) →
      x ∈ (pull f).range

variable {K : ClosedSubgroupScheme (Spec[k] A)} {f : A →ₐc[k] B}

theorem ConnectedActor.inj (h : ConnectedActor K f) : Function.Injective (pull f) :=
  injective_kPointsPullHom_of_surjective h.surj

variable [IsAlgClosed k]

theorem ConnectedActor.mem (h : ConnectedActor K f) (c : Cocharacter k (Spec[k] B)) :
    (cocharPush f c).hom ∈ K.pointsSubgroup (Gm k) := by
  apply (K.exists_cocharacter_iff_hom_mem _).mp
  apply K.exists_cocharacter_of_eval_mem
  intro t
  rw [push_eval]
  exact h.point _

theorem ConnectedActor.push_inj (h : ConnectedActor K f) :
    Function.Injective (cocharPush f) := by
  intro c d he
  apply cochar_ext_eval
  intro t
  apply h.inj
  rw [← push_eval,← push_eval,he]

variable [Algebra.FiniteType k A] (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)]
local notation "D₀" => identityComponentIdeal k (A ⧸ I)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk I) D₀

theorem connectedActor_component [(Ideal.comap (Ideal.Quotient.mk I)
    (identityComponentIdeal k (A ⧸ I))).IsHopfIdeal k] :
    ConnectedActor (ClosedSubgroupScheme.ofHopfIdeal k A I) (mkH I₀) := by
  refine ⟨Ideal.Quotient.mk_surjective, fun x => ?_, fun c hc => ?_, fun c hc x hu hx => ?_⟩
  · apply (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mpr
    intro a ha
    apply killsIdeal_kPointsPullHom_mk I₀ x a
    change Ideal.Quotient.mk I a ∈ D₀
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Ideal.zero_mem _
  · obtain ⟨d,rfl⟩ := ((ClosedSubgroupScheme.ofHopfIdeal k A I).exists_cocharacter_iff_hom_mem c).mpr hc
    have hd := cocharFactorsThrough_identityComponentIdeal (ClosedSubgroupScheme.ofHopfIdeal k A I) d
    rw [component_ideal] at hd
    exact ⟨_,restrict_push I₀ _ hd⟩
  · have hf := (ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff I c).mp
      (((ClosedSubgroupScheme.ofHopfIdeal k A I).exists_cocharacter_iff_hom_mem c).mpr hc)
    obtain ⟨y,rfl⟩ := exists_kPointsPullHom_mk_eq I
      ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I x).mp hx)
    have hy := (uni_inc_iff I c hf y).mp hu
    rw [inc_range,mem_killSubgroup_iff]
    apply (killsIdeal_comap_mk_iff_pull I D₀ y).mpr
    have : (dynamicUnipotentIdeal k (A ⧸ I) (cocharRestrict I c hf)).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_dynamicUnipotent _)
    exact fun a ha =>
      (killsIdeal_unipotent_iff k _).mpr hy a (identityComponentIdeal_le_of_isPrime _ ha)

end AlgebraicGeometry.GroupScheme
