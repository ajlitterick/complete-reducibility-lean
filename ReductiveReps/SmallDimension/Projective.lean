import ReductiveReps.SmallDimension.Scalars
import ReductiveReps.Weights.Equivariant

/-! # Comparison of operators modulo the centre

On a simple rational module the centre acts by scalars. When a map
surjects modulo the centre, simplicity pulls back along it and
semisimplicity on a subgroup can be checked on the inverse image of
the corresponding subgroup in the central quotient. -/

open Subgroup
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k G D Q V : Type*} [Field k] [IsAlgClosed k] [Group G] [Group D] [Group Q]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k G V} (q : G →* Q) (hk : ∀ x, q x = 1 → x ∈ center G)

include hk in
private theorem scalar_multiple (hρ : NoSub ρ) {x y : G} (h : q x = q y) :
    ∃ c : k, ρ x = c • ρ y := by
  have hz := hk (x * y⁻¹) (by rw [map_mul,map_inv,h,mul_inv_cancel])
  obtain ⟨c,hc⟩ := exists_scalar hρ (x := ρ (x * y⁻¹)) fun g => by
    rw [← map_mul,← map_mul,mem_center_iff.mp hz,mul_inv_cancel_right]
  refine ⟨c,?_⟩
  calc
    ρ x = ρ (x * y⁻¹) * ρ y := by rw [← map_mul,inv_mul_cancel_right]
    _ = c • ρ y := by rw [hc,smul_mul_assoc]; rfl

variable (f : D →* G) (hs : Function.Surjective (q.comp f))

include hk hs

theorem noSub_pull (hρ : NoSub ρ) : NoSub (ρ.comp f) := by
  intro U hU
  apply hρ U
  intro x v hv
  obtain ⟨y,hy⟩ := hs (q x)
  obtain ⟨c,hc⟩ := scalar_multiple q hk hρ (y := f y) hy.symm
  rw [hc,LinearMap.smul_apply]
  exact U.smul_mem c (hU y v hv)

theorem semisimple_mod_centre (hρ : NoSub ρ) (H : Subgroup G)
    (h : (Representation.restrict (ρ.comp f)
      ((H.map q).comap (q.comp f))).IsSemisimpleRepresentation) :
    (ρ.restrict H).IsSemisimpleRepresentation := by
  refine semisimple_of_scalar_operators h ?_ ?_
  · rintro ⟨x,y,hy,he⟩
    exact ⟨⟨y,hy⟩,scalar_multiple q hk hρ (x := f x) he.symm⟩
  · intro y
    obtain ⟨x,hx⟩ := hs (q y.val)
    exact ⟨⟨x,y,y.property,hx.symm⟩,scalar_multiple q hk hρ (y := f x) hx.symm⟩

end AlgebraicGeometry.GroupScheme.BHMR
