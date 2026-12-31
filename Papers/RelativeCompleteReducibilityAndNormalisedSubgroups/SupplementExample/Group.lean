import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Maps

/-! # The affine algebraic group in Remark 3.2 -/

open AlgebraicGeometry WithConv
open scoped TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] (a : k)
local notation:max "A" => Coords a
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

local instance : _root_.IsReduced (k ⊗[k] A) :=
  isReduced_of_injective (Algebra.TensorProduct.lid k A).toAlgHom
    (Algebra.TensorProduct.lid k A).injective

noncomputable instance : Bialgebra k A :=
  ChartLaw.bialgebra (k := k) (comul a) (counit a)
    (fun x y z => by
      obtain ⟨p,rfl⟩ := point_surjective a x
      obtain ⟨q,rfl⟩ := point_surjective a y
      obtain ⟨r,rfl⟩ := point_surjective a z
      rw [mul_point,mul_point,mul_point,mul_point,op_assoc])
    (fun x => by
      obtain ⟨p,rfl⟩ := point_surjective a x
      rw [unit_point,mul_point,op_left])
    (fun x => by
      obtain ⟨p,rfl⟩ := point_surjective a x
      rw [unit_point,mul_point,op_right])

noncomputable instance : HopfAlgebra k A :=
  HopfAlgebra.ofAlgHom (antipode a)
    (ChartLaw.antipode (k := k) (comul a) (counit a) (antipode a)
      (AlgHom.id k A) fun x => by
      obtain ⟨p,rfl⟩ := point_surjective a x
      rw [AlgHom.comp_id,inv_point,mul_point,rev_left,unit_point])
    (ChartLaw.antipode (k := k) (comul a) (counit a) (AlgHom.id k A)
      (antipode a) fun x => by
      obtain ⟨p,rfl⟩ := point_surjective a x
      rw [AlgHom.comp_id,inv_point,mul_point,rev_right,unit_point])

noncomputable def g (p : Data k) : Pt A := toConv (point a p)

theorem g_surj : Function.Surjective (g a) := by
  intro x
  obtain ⟨p,hp⟩ := point_surjective a x.ofConv
  exact ⟨p,congrArg toConv hp⟩

theorem g_inj : Function.Injective (g a) :=
  fun _ _ h => point_injective a (congrArg ofConv h)

theorem g_mul (p q : Data k) : g a p * g a q = g a (op a p q) := by
  rw [g,g,g,AlgHom.convMul_def]
  have he := mul_point a p q
  rw [ChartLaw.mul,Algebra.TensorProduct.productMap_eq_comp_map,AlgHom.comp_assoc] at he
  exact congrArg WithConv.toConv he

theorem g_one : g a (false,1,0) = 1 := rfl

theorem g_inv (p : Data k) : (g a p)⁻¹ = g a (rev a p) :=
  inv_eq_of_mul_eq_one_right (by rw [g_mul,rev_right,g_one])

theorem g_tag (p : Data k) :
    (g a p).ofConv (tag a) = if p.1 then 1 else 0 := point_tag a p

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
