import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Components
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Cycle

/-! # The presentation of H in Remark 3.2 -/

open AlgebraicGeometry WithConv Subgroup
open scoped Pointwise
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] (a : k)
local notation:max "N" => WithConv (Coords a →ₐ[k] k)
local notation:max "X" => zpowers (lift a)

theorem H_comm (x : N) (hx : x ∈ H a) (y : N) (hy : y ∈ H a) : x*y = y*x := by
  obtain ⟨i,v,rfl⟩ := hx
  obtain ⟨j,w,rfl⟩ := hy
  rw [g_mul,g_mul]
  simp [op,twist_one,Bool.xor_comm,add_comm,and_comm]

theorem semidirect : Disjoint (K a) (H a) ∧ (K a : Set N) * (H a : Set N) = Set.univ := by
  constructor
  · rw [Subgroup.disjoint_def]
    rintro _ ⟨m,rfl⟩ h
    obtain rfl := (g_H a false m 0).mp h
    exact map_one _
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨⟨i,m,z⟩,rfl⟩ := g_surj a x
    refine ⟨_,⟨m,rfl⟩,_,⟨i,z,rfl⟩,?_⟩
    change g a (false,m,0) * g a (i,1,z) = _
    rw [g_mul]
    simp [op,twist_one]

noncomputable def mulToH : X × U a →* N where
  toFun p := p.1.val * p.2.val
  map_one' := one_mul _
  map_mul' x y := by
    change x.1.val * y.1.val * (x.2.val * y.2.val) = x.1.val * x.2.val * (y.1.val * y.2.val)
    have hc := mem_center_iff.mp (U_central a x.2.property) y.1.val
    rw [mul_assoc,← mul_assoc y.1.val,hc,mul_assoc,mul_assoc]

noncomputable def relation : X × U a :=
  (⟨(lift a)^2,pow_mem (mem_zpowers _) _⟩,⟨(lift a)^2,lift_sq_mem a⟩)

variable [CharP k 2]

theorem range_mulToH : (mulToH a).range = H a := by
  apply le_antisymm
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    have h : X ≤ H a := zpowers_le.mpr (lift_mem a).1
    exact mul_mem (h x.property) (U_le_H a y.property)
  · rintro _ ⟨i,z,rfl⟩
    have h : g a (i,1,0) ∈ X := by
      cases i
      · exact one_mem _
      · exact mem_zpowers _
    refine ⟨(⟨_,h⟩,⟨_,(g_U a false 1 z).mpr ⟨rfl,rfl⟩⟩),?_⟩
    change g a (i,1,0) * g a (false,1,z) = _
    rw [g_mul]
    simp [op,twist_one]

theorem ker_mulToH : (mulToH a).ker = zpowers (relation a) := by
  apply le_antisymm
  · rintro ⟨x,y⟩ h
    have hxy : x.val * y.val = 1 := h
    have he : x.val = y.val⁻¹ := eq_inv_of_mul_eq_one_left hxy
    have hX : X ≤ M a := zpowers_le.mpr (lift_mem a).2
    have hx : x.val ∈ M a ⊓ U a :=
      ⟨hX x.property,by rw [he]; exact (U a).inv_mem y.property⟩
    rcases (M_inter_U a _).mp hx with h|h
    · rw [show (x,y) = 1 from Prod.ext (Subtype.ext h)
        (Subtype.ext (show y.val = 1 by rwa [h,one_mul] at hxy))]
      exact one_mem _
    · have hy : y.val = (lift a)^2 :=
        mul_left_cancel (hxy.trans (by rw [h,← sq,lift_four]))
      rw [show (x,y) = relation a from Prod.ext (Subtype.ext h) (Subtype.ext hy)]
      exact mem_zpowers _
  · exact zpowers_le.mpr (show (lift a)^2 * (lift a)^2 = 1 by rw [← sq,lift_four])

/-- Here X has order four and the second coordinate of the relation
is the element a of the additive group, as seen from `lift_sq`. -/
noncomputable def presentation : ((X × U a) ⧸ (mulToH a).ker) ≃* H a :=
  (QuotientGroup.quotientKerEquivRange _).trans (MulEquiv.subgroupCongr (range_mulToH a))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
