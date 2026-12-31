import AlgGroups.Structure.Isogeny.PointHom
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Centre

/-! # Equations for the subgroups of Remark 3.2 -/

open AlgebraicGeometry WithConv Subgroup
open scoped TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] (a : k)
local notation:max "N" => WithConv (Coords a →ₐ[k] k)

noncomputable def height : Coords a := diag a (1 ⊗ₜ[k] Polynomial.X)

theorem height_g (i : Bool) (m : SL k) (z : k) :
    (g a (i,m,z)).ofConv (height a) = z :=
  congrArg (fun p : Data k => p.2.2) (send_generic a (i,m,z))

noncomputable def coord : Coord k →ₐ[k] Coords a :=
  (diag a).comp Algebra.TensorProduct.includeLeft

theorem coord_g (i : Bool) (m : SL k) (z : k) (b : Coord k) :
    (g a (i,m,z)).ofConv (coord a b) = sPoint m b := by
  change prodPoint (k := k) m z (chart a i (diag a (b ⊗ₜ[k] (1 : Polynomial k)))) = _
  rw [chart_diag,prodPoint,Algebra.TensorProduct.productMap_apply_tmul,map_one,mul_one]

theorem K_closed : IsZariskiClosedPoints (K a) := by
  intro y hy
  obtain ⟨⟨i,m,z⟩,rfl⟩ := g_surj a y
  have ht := hy (tag a) ((mem_vanishingIdeal_iff _ _ _ _).mpr (by
    rintro _ ⟨n,rfl⟩
    exact (g_tag a (false,n,0)).trans rfl))
  have hz := hy (height a) ((mem_vanishingIdeal_iff _ _ _ _).mpr (by
    rintro _ ⟨n,rfl⟩
    exact height_g a false n 0))
  rw [g_tag] at ht
  rw [height_g] at hz
  rw [g_K]
  exact ⟨by cases i <;> simp_all,hz⟩

theorem H_closed : IsZariskiClosedPoints (H a) := by
  intro y hy
  obtain ⟨⟨i,m,z⟩,rfl⟩ := g_surj a y
  rw [g_H,← matrix_sPoint (k := k) m,← matrix_sPoint (k := k) (1 : SL k)]
  apply congrArg matrix
  apply AlgHom.ext
  intro b
  have he := hy (coord a b - algebraMap k _ (sPoint (1 : SL k) b))
    ((mem_vanishingIdeal_iff _ _ _ _).mpr (by
      rintro _ ⟨j,w,rfl⟩
      rw [map_sub,coord_g,AlgHom.commutes,show ∀ y : k, algebraMap k k y = y from fun _ => rfl,sub_self]))
  rwa [map_sub,coord_g,AlgHom.commutes,show ∀ y : k, algebraMap k k y = y from fun _ => rfl,sub_eq_zero] at he

theorem U_closed : IsZariskiClosedPoints (U a) := by
  intro y hy
  obtain ⟨⟨i,m,z⟩,rfl⟩ := g_surj a y
  have ht := hy (tag a) ((mem_vanishingIdeal_iff _ _ _ _).mpr (by
    rintro _ ⟨x,rfl⟩
    exact (g_tag a (false,1,x.toAdd)).trans rfl))
  have h : g a (i,m,z) ∈ H a := by
    apply H_closed
    intro b hb
    exact hy b ((mem_vanishingIdeal_iff _ _ _ _).mpr fun _ ⟨x,hx⟩ =>
      (mem_vanishingIdeal_iff _ _ _ _).mp hb _ ⟨false,x.toAdd,hx⟩)
  rw [g_tag] at ht
  rw [g_U]
  exact ⟨by cases i <;> simp_all,(g_H a _ _ _).mp h⟩

theorem M_closed [CharP k 2] : IsZariskiClosedPoints (M a) := by
  intro y hy
  obtain ⟨⟨i,m,z⟩,rfl⟩ := g_surj a y
  have he := hy (height a * (height a - algebraMap k _ a)) ((mem_vanishingIdeal_iff _ _ _ _).mpr (by
    rintro _ ⟨j,n,w,hw,rfl⟩
    rw [map_mul,map_sub,height_g,AlgHom.commutes,show ∀ y : k, algebraMap k k y = y from fun _ => rfl,mul_eq_zero,sub_eq_zero]
    exact hw))
  rw [map_mul,map_sub,height_g,AlgHom.commutes,show ∀ y : k, algebraMap k k y = y from fun _ => rfl,mul_eq_zero,sub_eq_zero] at he
  exact (g_M a i m z).mpr he

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
