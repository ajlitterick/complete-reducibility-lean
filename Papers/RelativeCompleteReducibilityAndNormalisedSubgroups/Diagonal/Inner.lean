import CompleteReducibility.NormalSubgroupRelative
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Quotient

/-! # The adjoint quotient for normalising subgroups acting by inner automorphisms -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" Z:max => Spec.mapMulEquiv (R := k) (S := Z) (T := k)

open Subgroup ClassicalGroups

variable {E : ClassicalForm k X} {e : X ≃ₗ[k] (Fin d → k)}
  {K H : Subgroup (X ≃ₗ[k] X)}

local notation "R" => classicalRing E e
local notation "P" => actorIdeal E e K
local notation "P₀" => Ideal.comap (Ideal.Quotient.mk P) (identityComponentIdeal k (R ⧸ P))
local notation "Rₙ" => vanishingIdeal k R (normaliserPoints k P₀)
local notation "N" => normalizer (K : Set (X ≃ₗ[k] X)) ⊓ classical E e
local notation "C" => centralizer (K : Set (X ≃ₗ[k] X))
local notation "mₙ" => matrixMap E e K

variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B]

local notation "J" => identityComponentIdeal k B

namespace Actor

variable (h : Actor E e K) (hr : ClassicalReductive E e)
  (π : B →ₐc[k] (normaliserRing E e K)) (hs : Function.Surjective (kPointsPullHom π))
  (hk : (kPointsPullHom π).ker =
    (centralizer (K : Set (X ≃ₗ[k] X))).comap (matrixMap E e K))

include h hr hs hk

set_option maxHeartbeats 700000 in
/-- The image of K in N/C is the identity component. The kernel on
K is exactly Z(K), by the specified kernel formula on N. -/
theorem image_actor : quotientImage π K = V J := by
  obtain ⟨i,hi,hq,_⟩ := actor_quotient_map hr P h.reductive π hs (hk.trans h.centraliser_eq.symm)
  have hpi : K.comap mₙ = (pull i).range := by
    apply Subgroup.map_injective (kPointsPullHom_mk_injective (k := k) Rₙ)
    refine ((h.inclusion_preimage (le_inf le_normalizer h.le)).trans (pre_eq E e K)).trans ?_
    rw [← MonoidHom.range_comp,
      ← kPointsPullHom_comp,hi,kPointsPullHom_comp,MonoidHom.range_comp,inc_range]
    have := (comap_mk_hopfIdeal_properties (k := k) P (identityComponentIdeal k (R ⧸ P))).1
    exact ((comap_points P _).symm.trans (h.points_component P₀ h.component_eq)).symm
  rw [quotientImage,hpi,← MonoidHom.range_comp,← kPointsPullHom_comp,hq]

omit hr hs [Algebra.FiniteType k B] [_root_.IsReduced B] in
lemma image_le_actor (hi : H ≤ K ⊔ (C ⊓ classical E e)) :
    quotientImage π H ≤ quotientImage π K := by
  let Y := (quotientImage π K).comap (pull π)
  have hy : K ⊔ (C ⊓ classical E e) ≤ Y.map mₙ := by
    apply sup_le
    · intro x hx
      obtain ⟨t,rfl⟩ := h.matrix_range.ge ⟨le_normalizer hx,h.le hx⟩
      exact ⟨t,⟨t,hx,rfl⟩,rfl⟩
    · intro x hx
      obtain ⟨t,rfl⟩ := h.matrix_range.ge ⟨centralizer_le_normalizer _ hx.1,hx.2⟩
      have ht : pull π t = 1 := (MonoidHom.mem_ker).mp (hk.ge hx.1)
      exact ⟨t,Subgroup.mem_comap.mpr (by rw [ht]; exact Subgroup.one_mem _),rfl⟩
  have hin : Function.Injective mₙ := natural_injective.comp (kPointsPullHom_mk_injective _)
  apply Subgroup.map_le_iff_le_comap.mpr
  exact (Subgroup.comap_mono (f := mₙ) (hi.trans hy)).trans
    (Subgroup.comap_map_eq_self_of_injective hin Y).le

/-- When H acts by inner automorphisms one may test the image
in (N/C)° = K/Z(K) itself, without a condition on the component order. -/
theorem inner_comparison (hi : H ≤ K ⊔ (C ⊓ classical E e)) :
    Relative E e K H ↔ IsGCompletelyReducible k (B ⧸ J)
      (((quotientImage π H).comap (inc J)).map (ev (B ⧸ J)).toMonoidHom) := by
  have hh : H ≤ N := hi.trans (sup_le (le_inf le_normalizer h.le)
    (inf_le_inf_right _ (centralizer_le_normalizer _)))
  obtain ⟨hb,hc⟩ := h.comparison hr π hs hk
  have hle : quotientImage π H ≤ (inc J).range := by
    rw [inc_range, ← h.image_actor hr π hs hk]
    exact h.image_le_actor π hk hi
  rw [hc H hh, ← isGCompletelyReducible_map_pull_iff_of_normal J hb (fun g n hn =>
    (normal_killSubgroup_identityComponentIdeal (k := k) (B := B)).conj_mem n hn g),
    Subgroup.map_comap_eq_self hle]

end Actor

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
