import AlgGroups.Structure.Rationality.SeparableDescent
import CompleteReducibility.Relative.Descent.Instability
import CompleteReducibility.Relative.Descent.ScalarExtension

/-! # A Galois-stable proper parabolic obstructs relative complete reducibility -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

open WeightFiltration

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [IsAlgClosed k] [Algebra.FiniteType F A]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {H : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}
  {c : Cocharacter k (Spec[k] (k ⊗[F] A))}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Sep" => (separableClosure F k)

set_option maxHeartbeats 600000 in
omit [Algebra.FiniteType F A] in
private theorem transfer_parabolic {E D : Type u} [Field E] [Algebra E k]
    [CommRing D] [HopfAlgebra E D] [Algebra.FiniteType E D]
    (e : (k ⊗[E] D) ≃ₐc[k] Gr) (hG : IsReductive k (Spec[k] (k ⊗[E] D)))
    (hr : RationalCochar (k := k) (A₀ := D) E (transferCochar e c)) :
    IsDefinedOver E ((dynamicParabolic k Gr c).map
      (transferPoints (A := Gr) (B := k ⊗[E] D) e)) := by
  have := isReduced_of_isReductive hG
  have he : (dynamicParabolic k Gr c).map
      (transferPoints (A := Gr) (B := k ⊗[E] D) e) =
      dynamicParabolic k (k ⊗[E] D) (transferCochar e c) := by
    ext x
    obtain ⟨y,rfl⟩ := (transferPoints_bijective e).2 x
    rw [mem_map_iff_mem (transferPoints_bijective e).1, transferPoints_mem_par]
  rw [he]
  exact hr.parabolic

theorem defined_of_twist_invariant (hG : IsReductive k (Spec[k] Gr))
    (hr : RationalAt Sep c)
    (hi : ∀ γ : k ≃ₐ[F] k,
      dynamicParabolic k Gr (twistCochar γ c) = dynamicParabolic k Gr c) :
    IsDefinedOver F (dynamicParabolic k Gr c) := by
  have := isReduced_of_isReductive hG
  constructor
  · intro x hx
    apply (mem_dynamicParabolic_mapMulEquiv_iff _ _ c x).mpr
    apply (killsIdeal_parabolic_iff (c := c) k x).mp
    intro a ha
    exact hx _ fun y hy => (killsIdeal_parabolic_iff k y).mpr
      ((mem_dynamicParabolic_mapMulEquiv_iff _ _ c y).mp hy) _ ha
  · apply descend_separable_ideal
    · intro γ a ha x hx
      have hx' := twist_mem_par γ⁻¹ c ((mem_dynamicParabolic_mapMulEquiv_iff _ _ c x).mp hx)
      have hm := (mem_dynamicParabolic_mapMulEquiv_iff k Gr _ _).mpr hx'
      rw [hi] at hm
      have he := twist_semi γ (twist γ⁻¹ x) a
      rw [twist_mul, mul_inv_cancel, twist_one, ha _ hm, map_zero] at he
      exact he
    · obtain ⟨L,hL⟩ := (transfer_parabolic (F := F) (E := Sep) (A := A)
          (D := Sep ⊗[F] A) (k := k) (c := c) (towerEquiv F Sep k A).symm
          (reductive_extended Sep hG) ((rationalAt_iff Sep c).mp hr)).2
      rw [transfer_vanishing] at hL
      exact ⟨L,hL⟩

theorem obstruction_of_twist_invariant (hG : IsReductive k (Spec[k] Gr))
    (hr : RationalAt Sep c) (hc : c.hom ∈ K.pointsSubgroup (Gm k))
    (hp : ProperTest K H c)
    (hi : ∀ γ : k ≃ₐ[F] k,
      dynamicParabolic k Gr (twistCochar γ c) = dynamicParabolic k Gr c) :
    ¬ IsRelativelyGCompletelyReducibleOver F K H := by
  intro h
  obtain ⟨a,rfl⟩ := (K.exists_cocharacter_iff_hom_mem c).mpr hc
  obtain ⟨d,he,_,hd⟩ := h _ ⟨a,rfl⟩ (defined_of_twist_invariant hG hr hi) hp.1
  exact hp.2 ⟨d,he,hd⟩

end AlgebraicGeometry.GroupScheme
