import Mathlib.GroupTheory.Index
import ReductiveReps.ScalarExtension

/-! # Semisimplicity and restriction across an invertible index

Semisimplicity through a subgroup of index prime to the characteristic.
Average a projection over the left cosets of the subgroup.
-/
namespace Representation
variable {G W k : Type*} [Group G] [Field k] [AddCommGroup W] [Module k W]
  {ρ : Representation k G W}

/-- The averaging step for a component group. -/
theorem isSemisimpleRepresentation_of_index_ne_zero (N : Subgroup G)
    (hi : (N.index : k) ≠ 0) (h : (ρ.restrict N).IsSemisimpleRepresentation) :
    ρ.IsSemisimpleRepresentation := by
  classical
  have : N.FiniteIndex := ⟨fun hz => hi (by rw [hz,Nat.cast_zero])⟩
  have : Fintype (G ⧸ N) := Fintype.ofFinite _
  refine isSemisimpleRepresentation_of_exists_projection fun E hE => ?_
  obtain ⟨π,hπ,hid,he⟩ := h.exists_projection E fun g v hv => hE g v hv
  let f (a : G) := (ρ a).comp (π.comp (ρ a⁻¹))
  have hf (a : G) (b : G) (hb : b ∈ N) : f (a * b) = f a := by
    ext v
    change ρ (a * b) (π (ρ (a * b)⁻¹ v)) = ρ a (π (ρ a⁻¹ v))
    rw [mul_inv_rev,map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
    have e (w : W) : ρ b (π w) = π (ρ b w) := (he ⟨b,hb⟩ w).symm
    rw [e,← mul_apply_eq_comp (ρ b) (ρ b⁻¹),← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
  let F : G ⧸ N → Module.End k W := Quotient.lift f fun a b hab => by
    rw [← hf a (a⁻¹ * b) (QuotientGroup.leftRel_apply.mp hab),mul_inv_cancel_left]
  refine ⟨(N.index : k)⁻¹ • ∑ q, F q,?_,?_,?_⟩
  · intro v
    rw [LinearMap.smul_apply,LinearMap.sum_apply]
    apply E.smul_mem
    refine E.sum_mem fun q _ => ?_
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
    exact hE a _ (hπ _)
  · intro v hv
    have hh (q : G ⧸ N) : F q v = v := by
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
      change ρ a (π (ρ a⁻¹ v)) = v
      rw [hid _ (hE _ _ hv),← mul_apply_eq_comp (ρ a) (ρ a⁻¹),← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,hh,Finset.sum_const,Finset.card_univ,
      ← Nat.card_eq_fintype_card,← Nat.cast_smul_eq_nsmul k]
    exact inv_smul_smul₀ hi v
  · intro g v
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
    congr 1
    rw [← Equiv.sum_comp (MulAction.toPerm g) (fun q => F q (ρ g v))]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
    change ρ (g * a) (π (ρ (g * a)⁻¹ (ρ g v))) = ρ g (ρ a (π (ρ a⁻¹ v)))
    rw [← mul_apply_eq_comp (ρ (g * a)⁻¹) (ρ g),← map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,
      map_mul,mul_apply_eq_comp]

/-- Lift semisimplicity of the action of a subgroup of H to H. -/
theorem isSemisimpleRepresentation_restrict_of_relIndex_ne_zero {H N : Subgroup G}
    (hle : N ≤ H) (hi : (N.relIndex H : k) ≠ 0)
    (h : (ρ.restrict N).IsSemisimpleRepresentation) :
    (ρ.restrict H).IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_of_index_ne_zero (N.subgroupOf H) hi
    (h.of_same_operators ?_ ?_)
  · exact fun g => ⟨⟨⟨g.1,hle g.2⟩,g.2⟩,rfl⟩
  · exact fun g => ⟨⟨g.1.1,g.2⟩,rfl⟩

end Representation
