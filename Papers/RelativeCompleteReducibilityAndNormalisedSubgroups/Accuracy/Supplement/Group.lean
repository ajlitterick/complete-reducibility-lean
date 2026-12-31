import AlgGroups.Structure.Dynamic.ScalarExtension
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Supplement.CoordinateMaps

/-! # A smooth affine group with two torus components -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction

variable {F k : Type u} [Field F] [Field k] [Algebra F k] (a : Fˣ)
local notation:max "A" => Coords a
local notation:max "Gr" => (k ⊗[F] Coords a)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

noncomputable instance : Bialgebra F A :=
  ChartLaw.bialgebra (k := AlgebraicClosure F) (comul a) (counit a)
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

noncomputable instance : HopfAlgebra F A :=
  HopfAlgebra.ofAlgHom (antipode a)
    (ChartLaw.antipode (k := AlgebraicClosure F) (comul a) (counit a) (antipode a)
      (AlgHom.id F A) fun x => by
      obtain ⟨p,rfl⟩ := point_surjective a x
      rw [AlgHom.comp_id,inv_point,mul_point,rev_left,unit_point])
    (ChartLaw.antipode (k := AlgebraicClosure F) (comul a) (counit a) (AlgHom.id F A)
      (antipode a) fun x => by
      obtain ⟨p,rfl⟩ := point_surjective a x
      rw [AlgHom.comp_id,inv_point,mul_point,rev_right,unit_point])

noncomputable def g (p : Data k) : Pt Gr :=
  (extPts F k A k).symm (toConv (point a p))

theorem g_surj : Function.Surjective (g (k := k) a) := by
  intro x
  obtain ⟨p,hp⟩ := point_surjective a (extPts F k A k x).ofConv
  exact ⟨p,by rw [g,hp,toConv_ofConv,MulEquiv.symm_apply_apply]⟩

theorem g_inj : Function.Injective (g (k := k) a) := by
  intro p q h
  exact point_injective a (congrArg WithConv.ofConv ((extPts F k A k).symm.injective h))

theorem g_mul (p q : Data k) : g a p * g a q = g a (op (scalar a k) p q) := by
  rw [g,g,g,← map_mul]
  apply congrArg
  rw [AlgHom.convMul_def]
  have he := mul_point a p q
  rw [ChartLaw.mul,Algebra.TensorProduct.productMap_eq_comp_map,AlgHom.comp_assoc] at he
  exact congrArg WithConv.toConv he

theorem g_one : g a (false,(1 : kˣ),1) = 1 := by
  rw [g,← unit_point,ChartLaw.unit,show toConv ((Algebra.ofId F k).comp (counit a)) =
    (1 : WithConv (A →ₐ[F] k)) from rfl,map_one]

theorem g_eval (p : Data k) (x : A) :
    (g a p).ofConv (1 ⊗ₜ[F] x) = point a p x := by
  rw [← extPts_apply,g,MulEquiv.apply_symm_apply]

theorem g_tag (p : Data k) :
    (g a p).ofConv (1 ⊗ₜ[F] tag a) = if p.1 then 1 else 0 := by
  rw [g_eval,point_tag]

theorem g_V (p : Data k) :
    (g a p).ofConv (1 ⊗ₜ[F] (V a).val) = p.2.2.val := by
  rw [g_eval]
  exact congrArg Units.val (point_V a p)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction
